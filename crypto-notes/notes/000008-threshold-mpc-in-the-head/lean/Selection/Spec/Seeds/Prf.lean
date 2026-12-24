import Selection.Spec.PreGame
import Selection.Spec.Seeds.Games
/-! # The bound from pseudorandomness (`simulators:prf` of the paper) -/
namespace Selection.Seeds
open Faest
open Faest.Prog hiding pure bind
variable {O : Sig} {lam s m : Nat} {Q Q' A A' : Type}

/-- Translate the challenges, and compute each answer from the answer to the translated challenge. -/
def Adv.via (B : Adv O Q A) (ask : Q → Q') (answer : Q → A' → Prog O A) : Adv O Q' A' :=
  B.bind fun (qs, decide) =>
  .pure (qs.map ask, fun as => do decide (← mapList (fun (q, a) => answer q a) (qs.zip as)))

/-- The opening, if the children of the nodes of depth less than `j` are uniform, and those of the hidden nodes of depth
`j` are the given pairs. -/
def resume (T : Keyed O lam s 2) (Λ : Keyed O lam s m) (salt : BitVec s) :
    (j : Nat) → Paths → List (Blocks lam 2) → Prog O (Opening lam m)
  | 0, .node _ l r, c :: _ => do pure ((← walk T Λ salt l c[0]) ++ (← walk T Λ salt r c[1]))
  | j + 1, .node _ l r, cs | j + 1, .free l r, cs => do
    let n := (l.level j).length
    pure ((← resume T Λ salt j l (cs.take n)) ++ (← resume T Λ salt j r (cs.drop n)))
  | _, t, _ => do walk T Λ salt t (← bits lam)

def levelAdv (T : Keyed O lam s 2) (Λ : Keyed O lam s m) (B : TreeAdv O lam s m) (j : Nat) : PrfAdv O lam s 2 :=
  B.via (·.level j) fun t (salt, cs) => do pure (salt, ← resume T Λ salt j t cs)

def leafAdv (B : TreeAdv O lam s m) : PrfAdv O lam s m :=
  B.via (·.leaves) fun t (salt, outs) => do
    pure (salt, ⟨← mapList (fun v => do pure (v, ← bits lam)) t.cover, t.leaves.zip outs⟩)

/-- The challenge is at place `p` of list `i`. Earlier places get uniform strings, and later ones values of `F`. -/
def placeAdv (F : Keyed O lam s m) (B : PrfAdv O lam s m) (i p : Nat) : PrfAdv O lam s m :=
  B.bind fun (qs, decide) =>
  let nodes := qs.getD i []
  .pure ([(nodes.drop p).take 1], fun as => do
    let (salt, x) := as.headD (0, [])
    let before ← mapList (prfWorld .uniform) (qs.take i)
    let left ← mapList (fun _ => vec (bits lam) m) (nodes.take p)
    let right ← mapList (fun v => do F (← bits lam) salt v) (nodes.drop (p + 1))
    let after ← mapList (prfWorld F) (qs.drop (i + 1))
    decide (before ++ (if i < qs.length then [(salt, left ++ x ++ right)] else []) ++ after))

/-! ## Schemes with one tree -/

structure OneTree (S : Scheme) (lam s m : Nat) where
  /-- `i*` -/
  Idx : Type
  index : Option S.Ch → Prog Sig.empty Idx
  paths : Idx → Paths
  T : Keyed S.O lam s 2
  Λ : Keyed S.O lam s m
  /-- the signer with given values on the hidden paths -/
  signer : S.PK → S.Key → Option S.Ch → BitVec s × Opening lam m → Prog S.O S.Triple

namespace OneTree
variable {S : Scheme} (X : OneTree S lam s m)

def session (world : Paths → Prog S.O (BitVec s × Opening lam m)) (pk : S.PK) (w : S.Key) (ch : Option S.Ch) :
    Prog S.O S.Triple := do
  X.signer pk w ch (← world (X.paths (← coinsOnly (X.index ch))))

/-- The signer depends on the hidden nodes through the opening only, and it has the law of the simulator if the opening
is uniform. -/
def Fits (f : S.Others) (sim : S.Simulator) : Prop := ∀ pk w ch, 0 < mass (withFns f S.gen) (pk, w) →
  SameLaw (withFns f (S.realTriple pk w ch)) (withFns f (X.session (treeReal X.T X.Λ) pk w ch)) ∧
  SameLaw (withFns f (sim pk ch)) (withFns f (X.session treeIdeal pk w ch))

/-- The tree has depth at most `D`, at most `τ` hidden inner nodes at each depth and at most `τ` hidden leaves, all with
distinct names. -/
def Shape (τ D : Nat) : Prop := ∀ i, let t := X.paths i
  t.depth ≤ D ∧ (∀ j, (t.level j).length ≤ τ) ∧ t.leaves.length ≤ τ ∧ (t.inner ++ t.leaves).Nodup

def challenge : Prog S.O (S.Row × Option S.Ch × X.Idx) := do
  let R ← vec (bits S.h) S.c
  let ch ← S.sel R
  pure (R, ch, ← coinsOnly (X.index ch))

/-- Run `Gen`, draw the rows, name the hidden paths, and run the signer and the distinguisher on the openings. -/
def treeAdv (qp : Nat) (D : S.Distinguisher) : TreeAdv S.O lam s m := show Prog S.O _ from do
  let (pk, w) ← S.gen
  let cs ← vec X.challenge qp
  pure (cs.toList.map fun (_, _, i) => X.paths i, fun os => do
    D pk (← mapList (fun ((R, ch, _), o) => do pure (R, ← X.signer pk w ch o)) (cs.toList.zip os)))

/-- At most `n` distinct nodes, all among `kind` of the nodes that are hidden for one `i*`. -/
def Hidden (kind : Paths → List Nat) (n : Nat) (nodes : List Nat) : Prop :=
  nodes.Nodup ∧ nodes.length ≤ n ∧ ∃ i, nodes ⊆ kind (X.paths i)

end OneTree

/-! ## Statements -/

def sumTo (n : Nat) (f : Nat → Rat) : Rat := ((List.range n).map f).sum

/-- The error of the simulator is the advantage against the tree. -/
def ZkIsTree : Prop := ∀ S lam s m (X : OneTree S lam s m) f sim qp D, X.Fits f sim →
  S.advZk f sim qp D = (X.treeAdv qp D).adv f (treeReal X.T X.Λ) treeIdeal

def TreeHybrids : Prop := ∀ O lam s m f (T : Keyed O lam s 2) (Λ : Keyed O lam s m) (B : TreeAdv O lam s m) q D,
  B.Names q (·.depth ≤ D) →
  B.adv f (treeReal T Λ) treeIdeal = sumTo D (fun j => advPrf f T (levelAdv T Λ B j)) + advPrf f Λ (leafAdv B)

/-- The first bound. -/
def ZkFromPrf : Prop := ∀ S lam s m (X : OneTree S lam s m) f sim τ D qp Dist, X.Fits f sim → X.Shape τ D →
  let B := X.treeAdv qp Dist
  (∀ j, (levelAdv X.T X.Λ B j).Names qp (X.Hidden (·.inner) τ)) ∧ (leafAdv B).Names qp (X.Hidden (·.leaves) τ) ∧
  ∀ a b : Rat, (∀ j < D, advPrf f X.T (levelAdv X.T X.Λ B j) ≤ a) → advPrf f X.Λ (leafAdv B) ≤ b →
    S.advZk f sim qp Dist ≤ D * a + b

/-- The hybrid over the places of the lists, for the second bound. -/
def PrfFromOneKey : Prop := ∀ O lam s m f (F : Keyed O lam s m) (B : PrfAdv O lam s m) q n,
  B.Names q (·.length ≤ n) →
  (∀ i p, (placeAdv F B i p).Names 1 (·.length ≤ 1)) ∧
  advPrf f F B = sumTo q fun i => sumTo n fun p => advPrf f F (placeAdv F B i p)

/-- Both bounds together: each reduction names at most one node, which is hidden for some `i*`. -/
def ZkFromOneKey : Prop := ∀ S lam s m (X : OneTree S lam s m) f sim τ D qp Dist, X.Fits f sim → X.Shape τ D →
  let B := X.treeAdv qp Dist
  let inner j := placeAdv X.T (levelAdv X.T X.Λ B j)
  let leaf := placeAdv X.Λ (leafAdv B)
  (∀ j i p, (inner j i p).Names 1 (X.Hidden (·.inner) 1)) ∧ (∀ i p, (leaf i p).Names 1 (X.Hidden (·.leaves) 1)) ∧
  ∀ a b : Rat, (∀ j < D, ∀ i < qp, ∀ p < τ, advPrf f X.T (inner j i p) ≤ a) →
    (∀ i < qp, ∀ p < τ, advPrf f X.Λ (leaf i p) ≤ b) → S.advZk f sim qp Dist ≤ qp * τ * (D * a + b)

/-- The reductions make the calls of `B` and those of at most `q` expansions of hidden paths. -/
def ReductionCalls : Prop := ∀ O lam s m (T : Keyed O lam s 2) (Λ : Keyed O lam s m) p (a b n q : Nat),
  (∀ k salt v, (T k salt v).AtMost p a) → (∀ k salt v, (Λ k salt v).AtMost p b) →
  (∀ (B : TreeAdv O lam s m) (x y : Nat), B.Names q (fun t => t.inner.length ≤ x ∧ t.leaves.length ≤ y) →
    B.Calls p TreeFits n →
    (∀ j, (levelAdv T Λ B j).Calls p PrfFits (n + q * (x * a + y * b))) ∧ (leafAdv B).Calls p PrfFits n) ∧
  ∀ (B : PrfAdv O lam s m) (x : Nat), B.Names q (·.length ≤ x) → B.Calls p PrfFits n →
    ∀ i j, (placeAdv Λ B i j).Calls p PrfFits (n + q * x * b)

end Selection.Seeds
