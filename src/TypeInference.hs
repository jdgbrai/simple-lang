{-# Language DeriveTraversable #-}
{-# LANGUAGE FlexibleContexts  #-}
module TypeInference where

{-
This module works for one-off type terms, but once you store function names in a context, that may be passed 
in from the outside world (say interpreter) you need to keep track of the bound variables in the type.  
In particular, the bound variables may need to be refreshed occasionally.  See TypeInferenceCorrect.hs 
for how to keep track of bound variables in a type.
-}

import Language.Abs

import Control.Unification
import Control.Unification.IntVar
import Control.Unification.Types

import Control.Monad.Identity
import Control.Monad.Trans
import Control.Monad.Except
-- import Control.Monad.Reader
import Control.Monad.State.Strict

import qualified Data.Map as M
import TermUtils
import Data.Text (Text,pack)

-- import Debug.Trace
-- import qualified GHC.IO.Handle as TypeInferenceCorrect

{-
Unification is defined on absolutely (anarchaically) free data types.  To ensure this, 
the unification-fd package requires the datatype to be a formally free monad.  To 
define the ability for type unification we then need to write our language of types 
as the functor for which the free monad will give us back the language of types 
we actually want.  Oh, there's probably an additional benefit that one can then 
work in the codensity monad and then lower to the free monad obtaining the asymptotic speedup.
-}
data TypeF a =
    R
    | TUnit
    | TPair a a
    | TArr a a
    deriving (Show,Eq,Functor,Foldable,Traversable)

pair m n = UTerm $ TPair m n
unit = UTerm TUnit
real = UTerm R
arr m n = UTerm $ TArr m n

instance Unifiable TypeF where
    zipMatch R R = Just R
    zipMatch TUnit TUnit = Just TUnit
    zipMatch (TPair l1 r1) (TPair l2 r2) = Just $ TPair (Right (l1,l2)) (Right (r1,r2))
    zipMatch (TArr l1 r1) (TArr l2 r2) = Just $ TArr (Right (l1,l2)) (Right (r1,r2))
    zipMatch _ _ = Nothing

-- some convenient types 
type Type = UTerm TypeF IntVar
type IntBinding = IntBindingT TypeF Identity
type TypingFailure = UFailure TypeF IntVar

-- Convenience function for getting a fresh variable in the binding monad
getFreshVar :: (MonadTrans t1,BindingMonad t2 v m) => t1 m (UTerm t2 v)
getFreshVar = lift $ UVar <$> freeVar

{-
The idea here is that m will be identity for normal type inference activities, but 
if we need to do something more advanced with backtracking, we may change it to LogicT.
For now, we are thinking that we are working in mere IntBinding.

The goal is to translate the prolog definition of 
    Gamma ⊢ M : B
directly.  Thus, at the same time, we are translating the type inference rules to 
Haskell essentially verbatim from their specification as typing rules.
Here we infer the type of a term.  

But actually, we store the context gamma in the state monad for ease of adding 
  bindings introduced by patterns.

Should we convert this to using a reader monad?  Then we wouldn't have to do the expansion of inferPat by 
  convention
Change the use of String in the ExceptT in the following to be more descriptive...
  for example, FreeVariableError or ImportError, or something like that.
Could change the environment to hold the row,column information of the symbol along with the 
type in order to identify source locations of typing errors.
-}
type Value = Type
type TypeEnv = M.Map Text Value


retrieveTyFromEnv :: Text -> TypeEnv -> Maybe Type
retrieveTyFromEnv = M.lookup

insertTyToEnv :: Text -> Type -> TypeEnv -> TypeEnv
insertTyToEnv = M.insert

inferTerm :: Monad m => Term' a -> Type ->  ExceptT TypingFailure (IntBindingT TypeF (ExceptT String (StateT TypeEnv m))) Type
inferTerm term ty =
    case term of
        Var _ x -> do
            x_tyLookup <- lift $ lift $ lift $ gets (retrieveTyFromEnv (pIdentToText x))
            case x_tyLookup of
                Nothing -> lift $ lift $ throwError ("Variable: " ++ show x ++ " is not in scope")
                Just ty2 -> do
                    -- blip <- lift get
                    -- trace (show blip) (ty =:= ty)
                    -- ty2F <- freshen ty2 -- ty2 is hard tied to a specific variable number which messes up stuff on repeated use
                    ty2 =:= ty
        App _ m n -> do
            a_var <- getFreshVar
            b_var <- getFreshVar
            x_var <- getFreshVar
            x <- inferTerm m x_var  -- m : X
            a <- inferTerm n a_var -- n : A
            x =:= arr a b_var -- X = A -> B (so m: A -> B)
            ty =:= b_var -- m n : B
        Const _ d -> do
            ty =:= real
        Lam _ pats m -> do
            -- I'm pretty sure the following code isn't even right.  Each pattern should have it's own type...
            a <- getFreshVar
            -- patTys is stateful and we will need to reset the state 
            -- to be gamma on exist because Gamma \proves \lambda x . m : A \to B
            -- but we don't have Gamma,x:A \proves \lambda x . m : A \to B
            gamma <- lift $ lift $ lift  get
            patTys <- mapM (`inferPat` a) pats -- Gamma,pat:patTy
            b_var <- getFreshVar
            b <- inferTerm m b_var -- Gamma,pat:patTy \proves m : b
            -- now we have to reset Gamma, because only Gamma \proves lam x . m : A -> B
            lift $ lift $ lift $ put gamma
            let rightAssociatedArrows = rightAssocArrows patTys b
            ty =:= rightAssociatedArrows -- Gamma \proves \lambda pat.m : patTy -> b
        UnitTerm _ -> do
            ty =:= unit
        PairTerm _ m n -> do
            a_var <- getFreshVar
            a <- inferTerm m a_var
            b_var <- getFreshVar
            b <- inferTerm n b_var
            ty =:= pair a b
        LetTerm _ pat m n -> do
            a_var <- getFreshVar
            a <- inferTerm m a_var -- Gamma \proves m : a
            b_var <- getFreshVar
            z_var <- getFreshVar
            -- like for lambda we need to reset the context to gamma on exist so we copy it here
            gamma <- lift $ lift $ lift get
            patTy <- inferPat pat z_var -- Gamma,pat:z where pat:patTy so z = patTy
            b <- inferTerm n b_var -- Gamma,x:Z \proves n:B [A=patTy,B=TY]
            -- we have to reset Gamma, because only Gamma \proves let x = m in n : B
            lift $ lift $ lift $ put gamma
            a =:= patTy -- enforce A = patTy
            ty =:= b -- enforce B=Ty
        FstTerm _ m -> do
            x_var <- getFreshVar
            a_var <- getFreshVar
            b_var <- getFreshVar
            x <- inferTerm m x_var -- Gamma \proves m : X
            x =:= pair a_var b_var -- X = (A,B) 
            -- fst(m) : A
            a_var =:= ty
        SndTerm _ m -> do
            x_var <- getFreshVar
            a_var <- getFreshVar
            b_var <- getFreshVar
            x <- inferTerm m x_var -- Gamma \proves m:X
            x =:= pair a_var b_var -- X=(A,B)
            b_var =:= ty -- snd(m) : B


-- removePat pat = 
--     case pat of 
--         UnitPattern _ -> return ()
--         Singleton _ x -> lift $ lift $ lift $ modify (M.delete (pIdentToText x))
--         PairPattern _ p q -> do 
--             removePat p 
--             removePat q
-- removePats pats = mapM_ removePat pats

rightAssocArrows :: [Type] -> Type -> Type
rightAssocArrows tys ultimate = foldr arr ultimate tys
-- rightAssocArrows [] ultimate = ultimate
-- rightAssocArrows (t:tys) ultimate = arr t (rightAssocArrows tys ultimate)

inferPat :: Monad m => Pat' a -> Type ->  ExceptT TypingFailure (IntBindingT TypeF (ExceptT String (StateT TypeEnv m))) Type
inferPat pat ty =
    case pat of
        UnitPattern _ -> do
            ty =:= unit
        Singleton _ x -> do -- here's where we can add to the environment
            q <- getFreshVar
            ty =:= q
            lift $ lift $ lift $ modify (insertTyToEnv (pIdentToText x) ty)
            return ty
        -- (p,q)::(a,b) where p::A and q::A
        PairPattern _ p q -> do
            a_var <- getFreshVar
            a <- inferPat p a_var
            b_var <- getFreshVar
            b <- inferPat q b_var
            ty =:= pair a b




{-
Then we will at once infer the type of a list of functions.
The design we have here works because we have assumed that this language does not 
have recursion nor mutual recursion, and hence they can be sorted by their call graph.

However, a simple preprocessing step of running through a list of functions 
adding generating fresh variable types for each of them, and then storing all the 
variables in our map should suffice.
-}


-- A term m is typed if there exists a type b such that m : B
-- this is the prolog query inferTerm(cont,term,T).
inferQuery term = do
    q <- getFreshVar
    inferTerm term q

{-
In the unification monad, the bindings are not applied in step for efficiency reasons.  
And we want to delay apply the bindings as long as possible.  inferAndApply is really 
just an exit point for the type inference.
-}
inferAndApply term = do
    -- x <- getFreshVar
    the_ty <- inferQuery term
    applyBindings the_ty


restoreInferAndApply :: Monad m =>
     IntBindingState TypeF
     -> Term' a
     -> ExceptT
          TypingFailure
          (IntBindingT TypeF (ExceptT String (StateT TypeEnv m)))
          (UTerm TypeF IntVar)
restoreInferAndApply bindings term = do
    -- x <- getFreshVar :: Monad m => ExceptT TypingFailure (IntBindingT TypeF (ExceptT String (StateT TypeEnv m))) (UTerm TypeF IntVar)
    -- freshenAll bindings
    lift $ put bindings
    -- _1 <- getFreshVar
    -- _2 <- getFreshVar
    inferAndApply term
{-
We have a stack of four monad transformers that we wish to now unwrap to obtain a type.
We will discard the the typing context, the bindings, and condense down to just 
having knowledge of the exceptions or the resulting type.
 ExceptT TypingFailure (IntBindingT TypeF (ExceptT String (StateT Env m))) Type
-}
unwrapTypeMT :: s -> ExceptT e1 (IntBindingT t (ExceptT e2 (StateT s Identity))) a -> Either e2 (Either e1 a)
unwrapTypeMT cont = runIdentity . flip evalStateT cont . runExceptT . evalIntBindingT . runExceptT

unwrapTypeMTBindings  :: s -> ExceptT e1 (IntBindingT t (ExceptT e2 (StateT s Identity))) a -> Either e2 (Either e1 a,IntBindingState t)
unwrapTypeMTBindings cont = runIdentity . flip evalStateT cont . runExceptT . runIntBindingT . runExceptT

-- hack to get an arbitrary IntBindingState to initialize the environment in Main
getFreshVarSpecific :: IdentityT (IntBindingT TypeF Identity) Type
getFreshVarSpecific = getFreshVar

arbInitBinding :: IntBindingState TypeF
arbInitBinding = runIdentity $ execIntBindingT $ runIdentityT getFreshVarSpecific

{-
NOTE:::::::::::
Apparently I had it wrong in the notes above.  To get backtracking, the monad
immediately under the IntBindingT monad must be a Logic or LogicT monad, so you can't 
push the Logic monad all the way to the bottom, you have to keep it in the middle.
-}



-- Note: here we have to perform an expensive freshenAll...
-- The reason is that unification requires unique variables in the terms being unified.  Without freshening up, 
-- there can (and is in practice) a clash 

-- For the sake of type inferencing on the REPL, can we do better than freshening the entire list of types, say, e.g. the ones we need...
-- For sure, we could do a free variable analysis on the repl side, and then fill the context only with the variables that need to be freed.
-- You know what else we could do is perform a free variable type inference where free variables are initted.  Then we can do a unification of 
-- the free variables with the types in context.  That seems the best option...
-- TODO: REDO: produce a free variable type inference.  If a term is typeable then we unify the type with the expected type.
-- E.G. fst (1.0,1.0) would be typed to have C where fst :: (R,R) -> C.  Then we unify the free variables with context types.
fullTypeInfer :: TypeEnv -> Term' a -> Either String (Either TypingFailure Type)
fullTypeInfer cont term = unwrapTypeMT cont
    (   do
            freshCont <- freshenAll cont
            lift $ lift $ lift $ put freshCont
            inferAndApply term
    )

restoreAndFullTypeInfer :: IntBindingState TypeF -> TypeEnv -> Term' a -> Either String (Either TypingFailure Type,IntBindingState TypeF)
restoreAndFullTypeInfer bindings cont term = unwrapTypeMTBindings cont
    (   do
            x <- getFreshVar :: Monad m => ExceptT TypingFailure (IntBindingT TypeF (ExceptT String (StateT TypeEnv m))) (UTerm TypeF IntVar)
            -- freshCont <- freshenAll cont
            -- lift $ lift $ lift $ put freshCont
            restoreInferAndApply bindings term
    )

fullTypeInferError :: TypeEnv -> Term' a -> Either String Type
fullTypeInferError cont term =
    case fullTypeInfer cont term of
        Left msg -> Left msg
        Right result ->
            case result of
                Left unifError -> Left $ show unifError
                Right ty -> Right ty

restoreAndFullTypeInferError :: IntBindingState TypeF -> TypeEnv -> Term' a -> Either String (Type,IntBindingState TypeF)
restoreAndFullTypeInferError bindings cont term =
    case restoreAndFullTypeInfer bindings cont term of
        Left msg -> Left msg
        Right (result,binds) ->
            case result of
                Left unifError -> Left $ show unifError
                Right ty -> Right (ty,binds)

fullTypeInferFunctionError :: TypeEnv -> FunDef' a -> Either String Type
fullTypeInferFunctionError cont (Function _ _ m) = fullTypeInferError cont m

restoreAndFullTypeInferFunctionError :: IntBindingState TypeF -> TypeEnv -> FunDef' a -> Either String (Type,IntBindingState TypeF)
restoreAndFullTypeInferFunctionError bindings cont (Function _ _ body) = restoreAndFullTypeInferError bindings cont body




    -- data FunDef' a = Function a PIdent (Term' a)


-- Testing TODO: Make into proper tests
-- let x = 3.1 in (x,x)
egTerm = letVar "x" (constT 3.1) (pairT (var "x") (var "x")) -- : (R,R)
testEgTerm = case fullTypeInferError M.empty egTerm of
    (Right (UTerm (TPair (UTerm R) (UTerm R) ))) -> True
    _ -> False
egTerm2 = pairT (var "x") (var "x") -- fails in empty context. in context x:(R,R) egTerm2 : ((R,R),(R,R))
test1EgTerm2 = case fullTypeInferError M.empty egTerm2 of
    Left _ -> True
    _ -> False
test2EgTterm2 = case fullTypeInferError (M.insert (pack "x") (pair real real) M.empty) egTerm2 of
    (Right (UTerm (TPair (UTerm (TPair (UTerm R) (UTerm R))) (UTerm (TPair (UTerm R) (UTerm R))) )))
        -> True
    _ -> False
egTerm3 = var "x" -- fails in empty context.  in context x:(R,R) egTerm3 : (R,R)
test1EgTerm3 = case fullTypeInferError M.empty egTerm3 of
    Left _ -> True
    _ -> False
test2EgTerm3 = case fullTypeInferError (M.insert (pack "x") (pair real real) M.empty) egTerm3 of
    (Right (UTerm (TPair (UTerm R) (UTerm R) ))) -> True
    _ -> False

-- example that fails type inference due to a match failure
-- (\(x,y).x) 3.1
egTermMatchFailure =
    let xypat = pPat (sPat "x") (sPat "y")
    in let lamxyx = lamPat xypat (var "x")
       in app lamxyx (constT 3.1)


testEgTermMatchFailure = case fullTypeInfer M.empty egTermMatchFailure of
    (Right (Left (MismatchFailure _ _))) -> True
    _ -> False

fstTermSyn =
    let xypat = pPat (sPat "x") (sPat "y")
    in lamPat xypat (var "x")
sndTermSyn =
    let xypat = pPat (sPat "x") (sPat "y")
    in lamPat xypat (var "y")

fstT = app fstTermSyn -- fst(m)
sndT = app sndTermSyn -- snd(m)
-- example terms that succeed on projecting out of a product
egTermProjPair = letVar "x" (pairT (constT 1.1) (pairT (constT 1.1) (constT 2.3))) (fstT (var "x"))
testegTermProjPair = case fullTypeInferError M.empty egTermProjPair of
    Right (UTerm R) -> True
    _ -> False
-- the same term as egTermProjPair (to withing alpha equivalence) but with a fresh variable z
egTermProjPair2 = letVar "x" (pairT (constT 1.1) (pairT (constT 1.1) (constT 2.3))) (fstT (var "x"))
testegTermProjPair2 = case fullTypeInferError M.empty egTermProjPair2 of
    Right (UTerm R) -> True
    _ -> False

egTermProjPair3 = letVar "x" (pairT (constT 1.1) (pairT (constT 1.1) (constT 2.3))) (sndT (var "x"))
testegTermProjPair3 = case fullTypeInferError M.empty egTermProjPair3 of
    Right (UTerm (TPair (UTerm R) (UTerm R))) -> True
    _ -> False
egTermProjPair4 = letVar "x" (pairT (constT 1.1) (pairT (constT 1.1) (constT 2.3))) (sndT (sndT (var "x")))
testegTermProjPair4 = case fullTypeInferError M.empty egTermProjPair4 of
    Right (UTerm R) -> True
    _ -> False

-- TODO: Make 5 and 6 tests
egTermProjPair5 = fstT (pairT (pairT (constT 1.0) (constT 1.0)) (constT 1.0))
egTermProjPair6 = fstT (pairT (constT 1.0) (pairT (constT 1.0) (constT 1.0)))

egTermShadowBind = letVar "x" (constT 1.1) $ letVar "x" (pairT (constT 0.1) (constT 0.5)) (var "x")
testEgTermShadowBind = case fullTypeInferError M.empty egTermShadowBind of
    Right (UTerm (TPair (UTerm R) (UTerm R))) -> True
    _ -> False

-- example for simply disregarding information
egTermDisregard = letVar "x" (constT 1.1) $ pairT (constT 5) (constT 7) -- : (R,R)
egTermDisregard2 = letVar "x" (pairT (constT 5) (constT 7)) (constT 1.9) -- : R

testEgTermDisregard = case fullTypeInferError M.empty egTermDisregard of
    Right (UTerm (TPair (UTerm R) (UTerm R))) -> True
    _ -> False
testEgTermDisregard2 = case fullTypeInferError M.empty egTermDisregard2 of
    Right (UTerm R) -> True
    _ -> False

testUnit = case fullTypeInferError M.empty unitT of
    Right (UTerm TUnit) -> True
    _ -> False

egTermUnitDisregard = letVar "x" unitT (constT 9)
egTermUnitDisregard2 = letVar "x" (constT 55) unitT

testEgTermUnitDisregard = case fullTypeInferError M.empty egTermUnitDisregard of
    Right (UTerm R) -> True
    _ -> False

testEgTermUnitDisregard2 = case fullTypeInferError M.empty egTermUnitDisregard2 of
    Right (UTerm TUnit) -> True
    _ -> False

-- \x y . x y 
egTermCodeEv = lamVar "x" $ lamVar "y" $ app (var "x") (var "y")
testEgTermCodeEv = case fullTypeInferError M.empty egTermCodeEv of
    -- Right (UTerm (TArr (UTerm (TArr (UTerm x) (UTerm y))) (UTerm (TArr (UTerm z) (UTerm w))) ) )
    Right (UTerm (TArr (UTerm (TArr (UVar x) (UVar y)) ) (UTerm (TArr (UVar z) (UVar w)))))
        -> x == z && y == w
    _ -> False

-- \(x,y). x y
egTermCodeEv2 = lamPat (pPat (sPat "x") (sPat "y")) $ app (var "x") (var "y")
testEgTermCodeEv2 = case fullTypeInferError M.empty egTermCodeEv2 of
    Right (UTerm (TArr ( UTerm (TPair ( UTerm (TArr (UVar x) (UVar y)) ) (UVar z)) ) (UVar w)))
        -> x == z && y == w
    _ -> False

-- (let x = 1 in (x,x),let y = (1,1) in y)
egLetBranchPair = pairT (letVar "x" (constT 1) (pairT (var "x") (var "x"))) (letVar "y" (pairT (constT 1) (constT 1)) (var "y"))
testEgLetBranchPair = case fullTypeInferError M.empty egLetBranchPair of
    (Right (UTerm (TPair (UTerm (TPair (UTerm R) (UTerm R))) (UTerm (TPair (UTerm R) (UTerm R))) )))
        -> True
    _ -> False

-- this one needs to fail as x doesn't exist on the right branch
egLetBranchPair2 = pairT (letVar "x" (constT 1) (pairT (var "x") (var "x"))) (letVar "y" (pairT (constT 1) (constT 1)) (var "x"))
-- we use fullTypeInfer to ensure that this is a variable scope issue
testEgLetBranchPair2 = case fullTypeInferError M.empty egLetBranchPair2 of
    Left _ -> True
    _ -> False

-- same as egLetBranchPair but reusing the variable name x -- which has different types on the different branches
egLetBranchPair3 = pairT (letVar "x" (constT 1) (pairT (var "x") (var "x"))) (letVar "x" (pairT (constT 1) (constT 1)) (var "x"))
testEgLetBranchPair3 = case fullTypeInferError M.empty egLetBranchPair3 of
    (Right (UTerm (TPair (UTerm (TPair (UTerm R) (UTerm R))) (UTerm (TPair (UTerm R) (UTerm R))) )))
        -> True
    _ -> False

-- here x has different types on the different branches and the branches themselves have different types
-- (let x = 1 in (x,x), let x = (1,1) in (x,x)) : ((R,R),((R,R),(R,R)))
egLetBranchPair4 = pairT (letVar "x" (constT 1) (pairT (var "x") (var "x"))) (letVar "x" (pairT (constT 1) (constT 1)) (pairT (var "x") (var "x")))
testEgLetBranchPair4 = case fullTypeInferError M.empty egLetBranchPair4 of
    (Right (UTerm (TPair (UTerm (TPair (UTerm R) (UTerm R))) (UTerm (TPair (UTerm (TPair (UTerm R) (UTerm R))) (UTerm (TPair (UTerm R) (UTerm R))) )))))
        -> True
    _ -> False


-- This example should fail the occurs check
egTermSelfApp = lamVar "x" (app (var "x") (var "x"))
testEgTermSelfApp = case fullTypeInfer M.empty egTermSelfApp of
    Right (Left (OccursFailure _ _)) -> True
    _ -> False

-- similarly the Y combinator should fail typing
-- \lambda f . (\lambda x . f (x x)) (\lambda x . f (x x))
egYCombinator =
    lamVar "f" $ app fxx fxx
    where fxx = lamVar "x" $ app (var "f") (app (var "x") (var "x"))

testEgYCombinator = case fullTypeInfer M.empty egYCombinator of
    Right (Left (OccursFailure _ _)) -> True
    _ -> False

-- all the usual combinators of combinatory logic have a type
-- \f g x . f (g x)
egBCombinator = lamVar "f" $ lamVar "g" $ lamVar "x" $ app (var "f") (app (var "g") (var "x"))
-- \f x y . f y x == \f x y . (f y ) x
egCCombinator = lamVar "f" $ lamVar "x" $ lamVar "y" $ app (app (var "f") (var "y")) (var "x")
-- \x . x
egICombinator = lamVar "x" (var "x")
-- \f x . f x x
egWCombinator = lamVar "f" $ lamVar "x" $ app (app (var "f") (var "x")) (var "x")
-- \x y . x
egKCombinator = lamVar "x" $ lamVar "y" (var "x")
-- \x y z . x z (y z)
egSCombinator = lamVar "x" $ lamVar "y" $ lamVar "z" $ app (app (var "x") (var "z")) (app (var "y") (var "z"))

testCombinator comb = case fullTypeInferError M.empty comb of
    Right _ -> True
    _ -> False

testCombinators = map testCombinator [egBCombinator,egCCombinator,egICombinator,egKCombinator,egSCombinator,egWCombinator]

testAllCombinators = and testCombinators

egProdTerm1 = pairT (pairT (constT 1.1) (constT 1.1)) (constT 1.1) -- : ((R,R),R)
egProdTerm2 = pairT (constT 1.1) (pairT (constT 1.1) (constT 1.1)) -- : (R,(R,R))
egProdTerm10 = fstTerm egProdTerm1 -- (R,R)
egProdTerm11 = sndTerm egProdTerm1 -- R
egProdTerm100 = fstTerm egProdTerm10 -- R
egProdTerm101 = sndTerm egProdTerm10 -- R
egProdTerm20 = fstTerm egProdTerm2 -- R
egProdTerm21 = sndTerm egProdTerm2 -- (R,R)
egProdTerm210 = fstTerm egProdTerm21 -- R
egProdTerm211 = sndTerm egProdTerm21 -- R

testEgRRs = map testIsRR [egProdTerm10,egProdTerm21]
testEgRs = map testIsR [egProdTerm11,egProdTerm100,egProdTerm101,egProdTerm20,egProdTerm210,egProdTerm211]

testIsR t = case fullTypeInferError M.empty t of 
  Right (UTerm R) -> True
  _ -> False
testIsRR t = case fullTypeInferError M.empty t of
    Right (UTerm (TPair (UTerm R) (UTerm R))) -> True
    _ -> False




projType :: Type
projType = UTerm (TArr (UTerm (TPair (UVar (IntVar 0)) (UVar (IntVar 1)))) (UVar (IntVar 0)))
badEnv = M.insert (pack "f") projType M.empty
aTerm = app (var "f") $ app (var "f") $ pairT (pairT (constT 1.1) (constT 1.1)) (constT 1.1)
checkATerm = fullTypeInferError badEnv aTerm

testCheckATerm = case checkATerm of
    Right (UTerm R) -> True 
    _ -> False

typeChecks :: [Bool]
typeChecks = 
    testCombinators ++
    testEgRRs ++ 
    testEgRs ++
    [
        testEgTerm,
        test1EgTerm2,
        test1EgTerm3,
        test2EgTerm3,
        testEgTermMatchFailure,
        testegTermProjPair,
        testegTermProjPair2,
        testegTermProjPair3,
        testegTermProjPair4,
        testEgTermShadowBind,
        testEgTermDisregard,
        testEgTermDisregard2,
        testUnit,
        testEgTermUnitDisregard,
        testEgTermUnitDisregard2,
        testEgTermCodeEv,
        testEgTermCodeEv2,
        testEgLetBranchPair,
        testEgLetBranchPair2,
        testEgLetBranchPair3,
        testEgLetBranchPair4,
        testEgTermSelfApp,
        testEgYCombinator,
        testCheckATerm
    ]

-- Pair (Let "x" (Const 1) (Pair (Var "x") (Var "x"))) (Let "x" (Pair (Const 1) (Const 1)) (Pair (Var "x")(Var "x")))
-- Right 
-- (
-- TArr 
--     (TArr (IntVar (-9223372036854775801)) (IntVar (-9223372036854775800))) 
--     (TArr (IntVar (-9223372036854775801)) (IntVar (-9223372036854775800)))
-- )

-- type Pat = Pat' BNFC'Position
-- data Pat' a
--     = UnitPattern a
--     | Singleton a PIdent
--     | PairPattern a (Pat' a) (Pat' a)
--   deriving (C.Eq, C.Ord, C.Show, C.Read, C.Functor, C.Foldable, C.Traversable)

-- type Term = Term' BNFC'Position
-- data Term' a
--     = App a (Term' a) (Term' a)
--     | Var a PIdent
--     | Const a Double
--     | Lam a [Pat' a] (Term' a)
--     | UnitTerm a
--     | PairTerm a (Term' a) (Term' a)
--     | LetTerm a PIdent (Term' a) (Term' a)
--   deriving (C.Eq, C.Ord, C.Show, C.Read, C.Functor, C.Foldable, C.Traversable)