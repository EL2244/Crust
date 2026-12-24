/-!
# Batch inversion and products of all but one: executable definitions

Everything is over a type with a multiplication; the inversion is a parameter that is called once.
This file imports nothing; the theorems are in `NistP.Field.Batch`.
-/
namespace NistP.Limbs

variable {M : Type} [Mul M]

/-- Montgomery's trick with the running product `acc` of the elements before `xs`. The result is
the inverse of `acc` and the inverses of `xs`. On the way down one product an element, on the way
up two. -/
def batchGo (inv : M → M) (acc : M) : List M → M × List M
  | [] => (inv acc, [])
  | x :: xs =>
    let r := batchGo inv (acc * x) xs
    (r.1 * x, (r.1 * acc) :: r.2)

/-- Montgomery's simultaneous inversion: one call of `inv` and `3 (n - 1)` products. -/
def batchInv (inv : M → M) : List M → List M
  | [] => []
  | x :: xs => let r := batchGo inv x xs; r.1 :: r.2

/-- The same with zero inputs allowed: a zero is replaced by the stand-in `c` before, and its result
by `zero` after (both under masks in code). -/
def batchInvMasked (isZero : M → Bool) (c zero : M) (inv : M → M) (l : List M) : List M :=
  List.zipWith (fun x y => if isZero x then zero else y) l
    (batchInv inv (l.map fun x => if isZero x then c else x))

/-- A binary tree with elements at the leaves. -/
inductive PTree (M : Type) where
  | leaf (x : M)
  | node (l r : PTree M)

namespace PTree

def leaves : PTree M → List M
  | leaf x => [x]
  | node l r => l.leaves ++ r.leaves

/-- The product of the leaves; code keeps the product of every subtree, `n - 1` products. -/
def prod : PTree M → M
  | leaf x => x
  | node l r => l.prod * r.prod

/-- The way down: `u` times the product of all leaves but one, for each leaf; two products a node. -/
def down (u : M) : PTree M → List M
  | leaf _ => [u]
  | node l r => l.down (u * r.prod) ++ r.down (u * l.prod)

/-- Batch inversion by a tree: again `3 (n - 1)` products, and logarithmic depth if the tree is balanced. -/
def inv (inv : M → M) (t : PTree M) : List M := t.down (inv t.prod)

/-- The products of all leaves but one, without an inversion: the two subtrees of the root start
from each other's product. -/
def allButOne (l r : PTree M) : List M := l.down r.prod ++ r.down l.prod

end PTree

/-! ## The same programs with a counter of products -/

/-- A product, counted. -/
def mulC (a b : M) : StateM Nat M := fun n => (a * b, n + 1)

def batchGoC (inv : M → M) (acc : M) : List M → StateM Nat (M × List M)
  | [] => pure (inv acc, [])
  | x :: xs => do
    let a ← mulC acc x
    let r ← batchGoC inv a xs
    let u ← mulC r.1 x
    let v ← mulC r.1 acc
    pure (u, v :: r.2)

/-- A tree in which every node keeps the product of its leaves. -/
inductive KTree (M : Type) where
  | leaf (x : M)
  | node (p : M) (l r : KTree M)

def KTree.top {M : Type} : KTree M → M
  | leaf x => x
  | node p _ _ => p

/-- The way up: the product of every subtree, once. -/
def PTree.upC : PTree M → StateM Nat (KTree M)
  | .leaf x => pure (.leaf x)
  | .node l r => do
    let a ← l.upC
    let b ← r.upC
    let p ← mulC a.top b.top
    pure (.node p a b)

/-- The way down, from the kept products. -/
def KTree.downC (u : M) : KTree M → StateM Nat (List M)
  | .leaf _ => pure [u]
  | .node _ l r => do
    let a ← mulC u r.top
    let b ← mulC u l.top
    let x ← l.downC a
    let y ← r.downC b
    pure (x ++ y)

def PTree.invC (inv : M → M) (t : PTree M) : StateM Nat (List M) := do
  let k ← t.upC
  k.downC (inv k.top)

def PTree.allButOneC (l r : PTree M) : StateM Nat (List M) := do
  let a ← l.upC
  let b ← r.upC
  let x ← a.downC b.top
  let y ← b.downC a.top
  pure (x ++ y)

end NistP.Limbs
