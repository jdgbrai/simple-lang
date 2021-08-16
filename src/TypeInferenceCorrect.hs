
{-# Language DeriveTraversable #-}
{-# LANGUAGE FlexibleContexts  #-}



{- 
One notes that there were subtle issues with the type inference system used when combined with the ability to store 
function names with their types in the environment.  In particular, when you store the type of a symbol in an environment 
you usually want to describe exactly which of the variables are bound.  For example, consider the function 

    first (x,y) = x

It has type (a,b) -> a

Suppose then that we store this in our environment (f,(a,b) -> a)

Now, write down the term 

    first (first ((1,1),1))

Let's do type inference on this naively.
                                 ------------------------    -------------------------------
                                 first : Q [Q=(a,b)-> a]     ((1,1),1) : W    [W=((R,R),R)]
  -------------------------    -------------------------------------------------------------
  first : Y  [Y=(a,b)-> a]     first((1,1),1) : Z  [Q = W -> Z]
  ---------------------------------------------------------------
  first (first ((1,1),1)) : X   [Y = Z -> X]

Now try to solve for X
   Y = Z -> X, Y = (a,b) -> b, Q = W -> Z, Q=(a,b) -> a, W = ((R,R),R)
   ---------------------------------------------------------------------
   Y = Z -> X, Y = (a,b) -> b, Q = ((R,R),R) -> Z, Q=(a,b) -> a
   -----------------------------------------------------------------
   Z = (a,b), X = b, Q = ((R,R),R) -> Z, Q = (a,b) -> a
   --------------------------------------------------------
   Z = (a,b), X = b, ((R,R),R) = (a,b), Z = a
   --------------------------------------------------------
   a = (a,b), ...

And there is the occurs check.

Note, that had we translated out first, and written   (\(x,y).x)   (  (\(x,y).x)   ((1,1),1)  )
there would have been no problem.  We would see the same structure moving up the tree except the 
leaf node with first : Q [Q = (a,b) -> a] would have been first : Q [Q = (a',b') -> a' and then at the bottom
we would have a = (a',b'), no problem and the solution would have resolved.
Put differently as first is polymorphic its uses should be allowed to be instantiated differently, but 
we blocked this unintentionally by leaving the variables free.  An ad hoc solution would be to keep track of 
things that need to have their variables freshened.  However, we can give a more elegant solution by making 
types placed in the environment bound to a sort of type-term called a type-scheme.  Note that in the type of first what we are really 
saying is that 
    \forall a,b. (a,b) -> a
The solution of type-schemes was introduced by Damas and Milner in Principal type-schemes for functional programs, and we will 
essentially use their presentation.  Because of this we will have an invariant that all our variables stored in the environment 
will be presented by a full type scheme; i.e. no free variables.  Now at the current rank of polymorphism we are aiming for,
we won't have to worry about capture free instantiation of types.  However, when we move to vectors, we will have binders 
inside of types, so it makes sense to future proof this implementation.  We will use the Bound library to create 
scopes out of types so that all variables are bound and our type-schemes are locally nameless.

Of course, later we will re-implement this over the BoundAbs as well to clean up some of the nuisances with dealing with 
bound variables in our terms as well.

This means also that we need to be super clear about our type inference rules.  We will comment each of our cases with the type inference rule 
being used.
-}
module TypeInferenceCorrect where

import Control.Unification
import Control.Unification.IntVar
import Control.Unification.Types
import Language.AbsToBoundAbs (patToShape)
import Control.Monad.Identity
import Control.Monad.Trans
import Control.Monad.Except
-- import Control.Monad.Reader
import Control.Monad.State.Strict
import qualified Data.Map as M
import Language.Abs
import TermUtils
import qualified Data.List (elemIndex)
import Data.Text (Text)

import Paternalize (paternalize)
import qualified Data.Set as S

import qualified Data.Text as Text (pack)



import Bound
import qualified Data.Bifunctor as Bifun
-- import System.IO.Error (fullErrorType)

-- The following must come after all imports
-- I don't like using opaque suggestions like Void over map (const ()) because in the latter it's clear what the code is doing.
{-# ANN module "HLint: ignore Use void" #-}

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


type Type = UTerm TypeF IntVar

type IntBinding = IntBindingT TypeF Identity
type TypingFailure = UFailure TypeF IntVar

-- Convenience function for getting a fresh variable in the binding monad
getFreshVar :: (MonadTrans t1,BindingMonad t2 v m) => t1 m (UTerm t2 v)
getFreshVar = lift $ UVar <$> freeVar

streamFreshVars :: (MonadTrans t1,BindingMonad t2 v m,Monad (t1 m)) => Int -> t1 m [UTerm t2 v]
streamFreshVars n = mapM (const getFreshVar) [1 ..n]

-- Forall n t ~~~> n is the number of bound variables in the type t
-- Note that for every t, UTerm t is a monad by Freeness, hence we can use both abstract and instantiate.
data Scheme a = Forall Int (Scope Int (UTerm TypeF) a)

type TypeEnv a = M.Map Text (Scheme a)

retrieveTyFromEnv :: Text -> TypeEnv a -> Maybe (Scheme a)
retrieveTyFromEnv = M.lookup

insertTyToEnv :: Text -> Scheme a -> TypeEnv a -> TypeEnv a
insertTyToEnv = M.insert


{-
This convenience function allows us to pull the type of a symbol out of the environment and freshen up its variables.
-}
getFreshedTyEnv :: (Ord k, MonadTrans t1, BindingMonad TypeF a m, Monad (t1 m)) =>
    k -> M.Map k (Scheme a) -> t1 m (Maybe (UTerm TypeF a))
getFreshedTyEnv name tyEnv = case M.lookup name tyEnv of
    Nothing -> return Nothing
    Just scheme -> fullInstantiateWithFresh scheme


{-
This function takes a type and fully abstracts all of its free type variables creating a closed scheme.
We assume this is performed outside the monad (that is the type being stored had all bindings resolved),
and so we use our own free variable collector because we can't use the bindings in the monad.
-}
fullyAbstractType :: (Eq a) => UTerm TypeF a -> Scheme a
fullyAbstractType ty =
    let (size,theFreeVars) = freeVarsTypeList ty
    {-
    By construction length theFreeVars == size.  Hence if size == 0, then listToMap theFreeVars is (extensionally) equal to const Nothing.
    Then in fullInstantiateWithFresh, we will see the case EQ.  Then any time listToMap theFreeVars x returns Just _, x will be instantiated 
    with ().  However, listToMap theFreeVars is const Nothing, so the case of EQ will project "ty" as given here.
    In other words fullInstantiationWithFresh (fullyAbstractType ty) == ty whenever size == 0.
    -}
    in Forall size $ abstract (listToMap theFreeVars) ty

{-
This function re-instantiates a type scheme with brand new fresh variables.
So this version happens in the monad.  There is also a pretty printer 
version of this which instantiates type variables with a default stream of letters 
to allow a more canonical looking type.
-}
fullInstantiateWithFresh :: (MonadTrans t1, BindingMonad TypeF a m, Monad (t1 m))
    => Scheme a ->  t1 m (Maybe (UTerm TypeF a))
fullInstantiateWithFresh (Forall n sc) = case compare 0 n of
    EQ -> return $ Just $ instantiate (const (UTerm TUnit)) sc -- it's a type with no bound variables, so we just project the type out
    LT -> do -- this is the case that we have Forall a0,...,a_{n-1}. ty
        streamedFresh <- streamFreshVars n
        let freshiesNeeded = take n streamedFresh
        return $ Just $ instantiate (freshiesNeeded !!) sc
    GT -> return Nothing -- if n < 0 , that would mean the scheme has negatively many bound variables...

{-
This function should remind you why you love functional programming.
elemIndex :: Eq a => a -> [a] -> Maybe Int 
which "searches" for an element in a list may be equally regarded by flipping the arguments around 
as 
"elemIndex" :: Eq a => [a] -> a -> Maybe Int
which takes in a list and gives you a characteristic function for the list.
-}
listToMap :: Eq a => [a] -> a -> Maybe Int
listToMap = flip Data.List.elemIndex

{-
Collect the free variables of a type
-- -}
-- freeVarsType :: Ord a => UTerm TypeF a -> S.Set a
-- freeVarsType t = case t of
--   UVar a -> S.singleton a
--   UTerm tf -> case tf of
--     R -> S.empty
--     TUnit -> S.empty
--     TPair ut ut' -> S.union (freeVarsType ut) (freeVarsType ut')
--     TArr ut ut' -> S.union (freeVarsType ut) (freeVarsType ut')

-- {-
-- Since getting the size of a set is O(1) we prefer to get the 
-- number of free variables before converting to a list
-- -}
-- freeVarsTypeList :: Ord a => UTerm TypeF a -> (Int,[a])
-- freeVarsTypeList ty =
--     let theVars = freeVarsType ty
--     in (S.size theVars,S.toList theVars)

freeVarsTypeList :: UTerm TypeF a -> (Int,[a])
freeVarsTypeList ty = freeVarsTypeListAccum ty 0 []

freeVarsTypeListAccum ty sizeAcc varAcc = case ty of
    UVar a -> (sizeAcc+1,a:varAcc)
    UTerm R -> (sizeAcc,varAcc)
    UTerm TUnit -> (sizeAcc,varAcc)
    UTerm (TPair a b) ->
        let (newSize,newAcc) = freeVarsTypeListAccum b sizeAcc varAcc
        in freeVarsTypeListAccum a newSize newAcc
    UTerm (TArr a b) ->
        let (newSize,newAcc) = freeVarsTypeListAccum b sizeAcc varAcc
        in freeVarsTypeListAccum a newSize newAcc






{-
This is "Algorithm W" from Damas and Milner.
-}
inferTerm :: (Ignorable a,Monad m) => Term' a -> Type ->  ExceptT TypingFailure (IntBindingT TypeF (ExceptT String (StateT (TypeEnv IntVar) m))) Type
inferTerm term ty = case term of
  {-
  if term is x and we hold an assumption x:\forall a1,...,an.\tau', then 
    return (id,\tau) where id is the identity function (substitution) and \tau = \tau'[bi/ai] with all bj fresh.
  -}
  Var _ x -> do
      tyEnv <- lift $ lift $ lift get
      xTy <- getFreshedTyEnv (pIdentToText x) tyEnv
      case xTy of
        Nothing -> lift $ lift $ throwError ("Variable: " ++ show x ++ " is not in scope")
        Just xTyActual -> do
            xTyActual =:= ty
  Const _ x -> do
      ty =:= real
  UnitTerm _ -> do
      ty =:= unit
  PairTerm _ m n -> do
      a_var <- getFreshVar
      b_var <- getFreshVar
      a <- inferTerm m a_var
      b <- inferTerm n b_var
      ty =:= pair a b
  FstTerm _ m -> do
      a_var <- getFreshVar
      b_var <- getFreshVar
      x_var <- getFreshVar
      x <- inferTerm m x_var
      x =:= pair a_var b_var
      ty =:= a_var
  SndTerm _ m -> do
      a_var <- getFreshVar
      b_var <- getFreshVar
      x_var <- getFreshVar
      x <- inferTerm m x_var
      x =:= pair a_var b_var
      ty =:= b_var
  App _ m n -> do
      a_var <- getFreshVar
      b_var <- getFreshVar
      x_var <- getFreshVar
      x <- inferTerm m x_var -- m : X
      a <- inferTerm n a_var -- n : A
      x =:= arr a b_var      -- X = A -> B
      ty =:= b_var           -- m n : B
  {-
  When performing the type inference for \lambda expressions, algorithm W
  inserts the variables with fresh types into the environment unbound.  This 
  forces a variable to be used by the exact same type across the entire term.
  See comment for Let bindings for the contrast.

  To type Lam _ pas te : a1 -> ... an -> b in Gamma 
  where the type of each pattern in pas unifies with ai
  we remove all all references to variables in pas from Gamma and add the fresh type variables 
  to Gamma, and then infer that m : b.   We then reset gamma to what it was.
  -}
  Lam a pas m -> do
      gamma <- lift $ lift $ lift get -- Gamma, by itself.
      -- patTys
      patTysEnvs <- mapM inferPat pas -- patTysEnvs :: [(Type,Map Text Type)]
      let (patTys,envs) = unzip patTysEnvs -- patTypes :: [Type] , envs :: [Map Text Type]
    --   (patTys,envs) <- mapM inferPat pas -- where pas = p1,...,pn, patTys = a1,...,an where aj is a nested tuple of fresh type variables, the variables of which are in envsj
      -- By the above we overwrite any information about variables in pas in Gamma.  But recall we must first transform the types into schemes in which no variables are bound.
      let envSchemes = map (M.map (Forall 0 . abstract (const Nothing))) envs -- envSchemes :: [Data.Map.Map (Scheme a)]
      let symbToScheme = M.unions envSchemes
      -- now we modify the environment to have all the variables.  Note: Data.Map.union m1 m2 prefers keys in m1 to those in m2 -- so it will overwrite any keys in m2 that clash.
      lift $ lift $ lift $ modify  (M.union symbToScheme)
      b_var <- getFreshVar
      b <- inferTerm m b_var -- Gamma \cup {pi:Ai} \proves m : B
      -- immediately restore the context
      lift $ lift $ lift $ put gamma
      let rightAssociatedArrows = rightAssocArrows patTys b
      ty =:= rightAssociatedArrows
  {-
  When performing the type inference for Let bindings, algorithm W 
  insert the variables with *bound* types into the environment.  This allows 
  different uses of let bound variables to be used differently in a term.
  This also makes let x = m in n different from (\lambda x . m) n, as the former 
  latter, by the typing for Lambda expressions the type of x is unbound and thus 
  required to be a single (generic) type.

  To illustrate the difference consider that 
      \lambda f. (f 1, f (1,1))
  Does not type.  However 
      let f = \x . x in (f 1, f(1,1))
  Does.  
  Now if we were to try and "expand" the let expression by reversing
      (\lambda x . m) n ~~> let x = n in m
  We would write 
      (\f. (f1, f(1,1)) )  \x.x
  Which we know fails to type.      

  Let p = m in n.
  So first, we clone the environment, and infer the type of m *outside of the monad.*  Then we fully abstract m's type, and store 
  the appropriate reference in the environment.
  -}
  LetTerm _ p m n -> do
      gamma <- lift $ lift $ lift get
      -- we can't store m in the environment because we need to split it up and match the pieces to the pattern p.
      -- this is exactly what paternalize does.
    --   (tyP,_) <- inferPat p -- tyP is the type of the pattern over all psEnvs is the mapping of each variable in the pattern to a fresh type variable
      -- next we have to get the shape of p
      case patToShape p of
          Just shapeP -> do
              let patVars = listPatVars p
              let ms = paternalize shapeP m
              -- note that by construction we have that length patVars == length msTyped
              msTyped <- lift $ lift $ liftEither $ mapM (fullSchemeInferError gamma) ms -- msTyped :: [Scheme a]
              let localEnv = foldl  (\env (f,tyF) -> M.insert f tyF env) M.empty (zip patVars msTyped) -- localEnv :: M.Map Text (Scheme IntVar)
              -- now we set the local environment overwriting any information that exists in gamma
              -- note that M.union a b prefers keys in a so ignore keys in b in case of clash, and this is exactly what we want.
              lift $ lift $ lift $ modify (M.union localEnv)
              -- now, finally, we type check n with the new environment
              b_var <- getFreshVar
              b <- inferTerm n b_var
              -- restore the environment
              lift $ lift $ lift $ put gamma
              -- if this all passed, then the type of the term is b
              ty =:= b
          Nothing -> lift $ lift $ throwError $ "Invalid pattern: " ++ show (fmap (const ()) p) ++ " " ++ "\nContains duplicated variables."

    --   let ms = paternalize shP m
    --   case  fullSchemeInferError gamma m of
    --       Left msg -> lift $ lift $ throwError msg
    --       {-
    --       We now know the whole type of m.  However, m is being split up by pattern p in the let.
    --       Thus we need to split up m to get a term corresponding to each of the variables in the pattern p.
    --       This is exactly what paternalize does.  Note: this will be cleaned up in BoundTypeInference where we will no longer require an instance of Ignorable...
    --       The whole Ignorable thing is just a hack because of the awkward way in which BNFC made the terms a functor without making terminal nodes abstracted in 
    --       a nice way.  Honestly, there has to be a better way to do lalr parsing in Haskell that would allow action code on a custom data type but that doesn't 
    --       require keeping things like Alex and Happy straight immediately.
    --       -}
    --       Right scheme -> do
    --           undefined

    --    fullTypeInferError :: TypeEnv -> Term' a -> Either String Type



-- inferPat returns a type for the pattern together with an environment consisting of a fresh type variable for each variable encountered in the pattern
inferPat :: (MonadError e (t1 m), Fallible TypeF v e, BindingMonad TypeF v m,MonadTrans t1)
    => Pat' a
    -> t1 m (UTerm TypeF v, M.Map Text (UTerm TypeF v))
inferPat pat = case pat of
    UnitPattern _ -> do
        q <- getFreshVar
        q =:= UTerm TUnit
        return (q  ,M.empty)
    Singleton _ x -> do
        q <- getFreshVar
        return (q ,M.insert (pIdentToText x) q M.empty)
    PairPattern _ p q -> do
        (a,newEnv) <- inferPat p
        (b,newEnv2) <- inferPat q
        pq <- getFreshVar
        pq =:= pair a b
        return (pq,M.union newEnv newEnv2)

rightAssocArrows :: [Type] -> Type -> Type
rightAssocArrows tys ultimate = foldr arr ultimate tys

--  a <- getFreshVar
--             -- patTys is stateful and we will need to reset the state 
--             -- to be gamma on exist because Gamma \proves \lambda x . m : A \to B
--             -- but we don't have Gamma,x:A \proves \lambda x . m : A \to B
--             gamma <- lift $ lift $ lift  get
--             patTys <- mapM (`inferPat` a) pats -- Gamma,pat:patTy
--             b_var <- getFreshVar
--             b <- inferTerm m b_var -- Gamma,pat:patTy \proves m : b
--             -- now we have to reset Gamma, because only Gamma \proves lam x . m : A -> B
--             lift $ lift $ lift $ put gamma
--             let rightAssociatedArrows = rightAssocArrows patTys b
--             ty =:= rightAssociatedArrows -- Gamma \proves \lambda pat.m : patTy -> b

-- Unrwapping the computation section

{-
We want to know if a term is typeable, so we assert that there is a type q with m : q
-}
inferQuery term = do
    q <- getFreshVar
    inferTerm term q

{-
In the unification monad, the bindings are not applied in step for efficiency reasons.  
And we want to delay apply the bindings as long as possible.  inferAndApply is really 
just an exit point for the type inference.
-}
inferAndApply term = do
    the_ty <- inferQuery term
    applyBindings the_ty

{-
We have a stack of four monad transformers that we wish to now unwrap to obtain a type.
We will discard the the typing context, the bindings, and condense down to just 
having knowledge of the exceptions or the resulting type.
 ExceptT TypingFailure (IntBindingT TypeF (ExceptT String (StateT Env m))) Type
-}
unwrapTypeMT :: s -> ExceptT e1 (IntBindingT t (ExceptT e2 (StateT s Identity))) a -> Either e2 (Either e1 a)
unwrapTypeMT cont = runIdentity . flip evalStateT cont . runExceptT . evalIntBindingT . runExceptT

fullTypeInfer cont = unwrapTypeMT cont . inferAndApply

-- Glueing things together and deconstructing the monad transformers.
fullTypeInferError cont term = case fullTypeInfer cont term of
  Left msg -> Left msg
  Right (Left unifError) -> Left (show unifError)
  Right (Right ty) -> Right ty

fullSchemeInferError :: Ignorable a
    => TypeEnv IntVar
    -> Term' a
    -> Either String (Scheme IntVar)
fullSchemeInferError cont term = case fullTypeInferError cont term of
    Left msg -> Left msg
    Right ty -> Right $ fullyAbstractType ty

fullSchemeInferFunctionError :: Ignorable a 
    => TypeEnv IntVar
    -> FunDef' a 
    -> Either String (Scheme IntVar)
fullSchemeInferFunctionError cont (Function _ name body) = fullSchemeInferError cont body

fullPrettyTypeInfer cont term = case fullTypeInferError cont term of 
    Left msg -> msg 
    Right ty -> prettyPrintTypeFull ty


-- Pretty printing stuff

-- We assume an ample supply of variable names is given.
fullInstantiateWith :: Scheme a -> [a] -> UTerm TypeF a
fullInstantiateWith (Forall n scheme) vars =
    let neededVars = take n vars in -- :: [a]
    let absFun = \n -> UVar (neededVars !! n) in -- Int -> Identity a
    let theTy = instantiate absFun scheme in
    theTy

{-
This is just a default supply of string names to make a type look prettier and canonical.  In particular it's the stream 
  a,b,...,z,a0,b0...,a1,b1,...,a2,b2,....,
-}
defaultStringVarSupply :: [String]
defaultStringVarSupply =
    stringAtoZ ++
    [a ++ show n | n <- [0 ..] , a <- stringAtoZ]


stringAtoZ :: [String]
stringAtoZ = map return ['a' .. 'z']

defaultTextVarSupply :: [Text]
defaultTextVarSupply = map Text.pack defaultStringVarSupply

defaultIntSupply :: [Int]
defaultIntSupply = [0 ..]

defaultIntVarSupply :: [IntVar]
defaultIntVarSupply = map IntVar defaultIntSupply

-- To prettify a type, fully abstract it and then fully instantiate with the default string var supply
prettifyTypeVars :: Show a => UTerm TypeF a -> UTerm TypeF String
prettifyTypeVars ty = fullInstantiateWith (fullyAbstractType ( fmap show ty )) defaultStringVarSupply

prettyPrintType :: UTerm TypeF String -> String
prettyPrintType ty = case ty of
    UVar s -> s
    UTerm tf -> case tf of
      R -> "R"
      TUnit -> "(" ++ "_"
      (TPair ut ut') -> "(" ++ " " ++ prettyPrintType ut ++ " " ++ "," ++ " " ++ prettyPrintType ut' ++ " " ++ ")"
      (TArr ut ut') -> case ut of
          t@(UTerm (TArr a b)) -> "(" ++ " "  ++ prettyPrintType t ++ " " ++ ")" ++ " " ++ "->" ++ " " ++ prettyPrintType ut'
          _ -> prettyPrintType ut ++ " " ++ "->" ++ " " ++ prettyPrintType ut'

prettyPrintTypeFull :: Show a => UTerm TypeF a -> String
prettyPrintTypeFull = prettyPrintType . prettifyTypeVars

-- projType = UTerm (TArr (UTerm (TPair (UVar (IntVar 0)) (UVar (IntVar 1)))) (UVar (IntVar 0)))

prettifySchemeStringWith :: Show a => Scheme a -> [a] -> String
prettifySchemeStringWith scheme vars = prettyPrintTypeFull $ fullInstantiateWith scheme vars

prettyPrintSchemeText :: Scheme Text -> String
prettyPrintSchemeText scheme = prettifySchemeStringWith scheme defaultTextVarSupply
prettyPrintSchemeString :: Scheme String -> String
prettyPrintSchemeString scheme = prettifySchemeStringWith scheme defaultStringVarSupply
prettyPrintSchemeInt :: Scheme Int -> String
prettyPrintSchemeInt scheme = prettifySchemeStringWith scheme defaultIntSupply
prettyPrintSchemeIntVar :: Scheme IntVar -> String
prettyPrintSchemeIntVar scheme = prettifySchemeStringWith scheme defaultIntVarSupply

-- Testing -- TODO: Make into a real test using the haskell testing stuff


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
test2EgTterm2 = case fullTypeInferError (M.map fullyAbstractType (M.insert (Text.pack "x") (pair real real) M.empty)) egTerm2 of
    (Right (UTerm (TPair (UTerm (TPair (UTerm R) (UTerm R))) (UTerm (TPair (UTerm R) (UTerm R))) )))
        -> True
    _ -> False
egTerm3 = var "x" -- fails in empty context.  in context x:(R,R) egTerm3 : (R,R)
test1EgTerm3 = case fullTypeInferError M.empty egTerm3 of
    Left _ -> True
    _ -> False
test2EgTerm3 = case fullTypeInferError (M.map fullyAbstractType (M.insert (Text.pack "x") (pair real real) M.empty)) egTerm3 of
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
badEnv = M.insert (Text.pack "f") projType M.empty
aTerm = app (var "f") $ app (var "f") $ pairT (pairT (constT 1.1) (constT 1.1)) (constT 1.1)
checkATerm = fullTypeInferError (M.map fullyAbstractType badEnv) aTerm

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

allTestsPassed :: Bool
allTestsPassed = and typeChecks