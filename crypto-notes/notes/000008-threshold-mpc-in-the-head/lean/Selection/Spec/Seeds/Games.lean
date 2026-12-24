import Selection.Spec.Cipher
/-!
# One tree with seeds as keys: the games

The value of a node is the key under which the node is expanded. An inner node gives its children the values
`T k salt v`, and a leaf has commitment and stream `Λ k salt v`.
-/
namespace Selection.Seeds
open Faest
open Faest.Prog hiding pure bind
variable {O : Sig} {lam s m : Nat} {α Q A : Type}

/-- The hidden nodes of a tree and their open children, with their names. -/
inductive Paths where
  | opened (v : Nat)
  | leaf (v : Nat)
  | node (v : Nat) (l r : Paths)
  /-- two subtrees with independent uniform roots, as in a hybrid -/
  | free (l r : Paths)

namespace Paths

def cover : Paths → List Nat
  | opened v => [v]
  | leaf _ => []
  | node _ l r | free l r => l.cover ++ r.cover

def leaves : Paths → List Nat
  | opened _ => []
  | leaf v => [v]
  | node _ l r | free l r => l.leaves ++ r.leaves

def inner : Paths → List Nat
  | opened _ | leaf _ => []
  | node v l r => v :: (l.inner ++ r.inner)
  | free l r => l.inner ++ r.inner

/-- The hidden inner nodes of depth `j`. -/
def level : Nat → Paths → List Nat
  | 0, node v _ _ => [v]
  | j + 1, node _ l r | j + 1, free l r => level j l ++ level j r
  | _, _ => []

def depth : Paths → Nat
  | opened _ | leaf _ => 0
  | node _ l r | free l r => max l.depth r.depth + 1

end Paths

abbrev Blocks (lam m : Nat) := Vector (BitVec lam) m

/-- A function of a key, a salt and the name of a node. -/
abbrev Keyed (O : Sig) (lam s m : Nat) := BitVec lam → BitVec s → Nat → Prog O (Blocks lam m)

def Keyed.uniform : Keyed O lam s m := fun _ _ _ => vec (bits lam) m

/-- The opened nodes `z`, and the commitments and streams `(c, θ)` of the hidden leaves. -/
structure Opening (lam m : Nat) where
  z : List (Nat × BitVec lam)
  outs : List (Nat × Blocks lam m)

instance : Append (Opening lam m) := ⟨fun a b => ⟨a.z ++ b.z, a.outs ++ b.outs⟩⟩

/-- The opening, if the root has the value `k`. -/
def walk (T : Keyed O lam s 2) (Λ : Keyed O lam s m) (salt : BitVec s) : Paths → (k : BitVec lam) → Prog O (Opening lam m)
  | .opened v, k => pure ⟨[(v, k)], []⟩
  | .leaf v, k => do pure ⟨[], [(v, ← Λ k salt v)]⟩
  | .node v l r, k => do
    let c ← T k salt v
    pure ((← walk T Λ salt l c[0]) ++ (← walk T Λ salt r c[1]))
  | .free l r, _ => do pure ((← walk T Λ salt l (← bits lam)) ++ (← walk T Λ salt r (← bits lam)))

def uniformOpening (t : Paths) : Prog O (Opening lam m) := do
  let z ← mapList (fun v => do pure (v, ← bits lam)) t.cover
  let outs ← mapList (fun v => do pure (v, ← vec (bits lam) m)) t.leaves
  pure ⟨z, outs⟩

/-! ## Adversaries -/

/-- An adversary names its challenges, and then gets the answers. -/
abbrev Adv (O : Sig) (Q A : Type) := Prog O (List Q × (List A → Prog O Bool))

def Adv.play (B : Adv O Q A) (world : Q → Prog O A) : Prog O Bool := do
  let (qs, decide) ← B
  decide (← mapList world qs)

def Adv.adv (B : Adv O Q A) (f : (q : O.Q) → O.R q) (real ideal : Q → Prog O A) : Rat :=
  (withFns f (B.play real)).prob - (withFns f (B.play ideal)).prob

def Always (P : α → Prop) : Prog O α → Prop
  | .pure a => P a
  | .unif _ k => ∀ i, Always P (k i)
  | .query _ k => ∀ r, Always P (k r)

/-- At most `q` challenges, each of the kind `ok`. -/
def Adv.Names (B : Adv O Q A) (q : Nat) (ok : Q → Prop) : Prop :=
  Always (fun r => r.1.length ≤ q ∧ ∀ x ∈ r.1, ok x) B

/-- At most `n` calls of the kind `p`, for all answers of the right format. -/
def Adv.Calls (p : O.Q → Bool) (fits : Q → A → Prop) : Adv O Q A → Nat → Prop
  | .pure (qs, decide), n => ∀ as, as.length = qs.length → (∀ x ∈ qs.zip as, fits x.1 x.2) → (decide as).AtMost p n
  | .unif _ k, n => ∀ i, Calls p fits (k i) n
  | .query q k, n => if p q then 1 ≤ n ∧ ∀ r, Calls p fits (k r) (n - 1) else ∀ r, Calls p fits (k r) n

/-! ## The tree -/

abbrev TreeAdv (O : Sig) (lam s m : Nat) := Adv O Paths (BitVec s × Opening lam m)

def TreeFits (t : Paths) (a : BitVec s × Opening lam m) : Prop :=
  a.2.z.map (·.1) = t.cover ∧ a.2.outs.map (·.1) = t.leaves

def treeReal (T : Keyed O lam s 2) (Λ : Keyed O lam s m) (t : Paths) : Prog O (BitVec s × Opening lam m) := do
  let salt ← bits s
  pure (salt, ← walk T Λ salt t (← bits lam))

def treeIdeal (t : Paths) : Prog O (BitVec s × Opening lam m) := do
  let salt ← bits s
  pure (salt, ← uniformOpening t)

/-! ## Pseudorandomness under many keys, with one salt for each list of nodes -/

abbrev PrfAdv (O : Sig) (lam s m : Nat) := Adv O (List Nat) (BitVec s × List (Blocks lam m))

def PrfFits (nodes : List Nat) (a : BitVec s × List (Blocks lam m)) : Prop := a.2.length = nodes.length

def prfWorld (F : Keyed O lam s m) (nodes : List Nat) : Prog O (BitVec s × List (Blocks lam m)) := do
  let salt ← bits s
  pure (salt, ← mapList (fun v => do F (← bits lam) salt v) nodes)

def advPrf (f : (q : O.Q) → O.R q) (F : Keyed O lam s m) (B : PrfAdv O lam s m) : Rat :=
  B.adv f (prfWorld F) (prfWorld .uniform)

end Selection.Seeds
