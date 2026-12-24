import Selection.Spec.Mqom.Tree
/-!
# One tree for all leaves

Inner nodes carry their number: the root is 1 and node `v` has the children `2v` and `2v + 1`. Leaves are counted from
the left. As siblings add up to their parent, a tree is given by its leaves. A tree of bits marks the hidden leaves.
-/
namespace Selection.MqomOne
open Faest Selection.Mqom

inductive Shape where
  | leaf
  | node (id : Nat) (l r : Shape)

/-- The part below node `v` of the tree with `n` leaves, if `v` is `d` levels above the lowest one. -/
def heap (n : Nat) : (d v : Nat) → Shape
  | 0, _ => .leaf
  | d + 1, v => if v < n then .node v (heap n d (2 * v)) (heap n d (2 * v + 1)) else .leaf

def Shape.size : Shape → Nat
  | leaf => 1
  | node _ l r => l.size + r.size

inductive Heap (α : Type) : Shape → Type where
  | leaf (a : α) : Heap α .leaf
  | node {id : Nat} {l r : Shape} (left : Heap α l) (right : Heap α r) : Heap α (.node id l r)

namespace Heap
variable {α β : Type}

/-- Leaf number `j` holds `f (start + j)`. -/
def ofFn (f : Nat → α) : (s : Shape) → (start : Nat) → Heap α s
  | .leaf, start => leaf (f start)
  | .node _ l r, start => node (ofFn f l start) (ofFn f r (start + l.size))

def map (f : α → β) : {s : Shape} → Heap α s → Heap β s
  | _, leaf a => leaf (f a)
  | _, node l r => node (l.map f) (r.map f)

def toList : {s : Shape} → Heap α s → List α
  | _, leaf a => [a]
  | _, node l r => l.toList ++ r.toList

/-- The value of the root. -/
def sum : {s : Shape} → Heap K s → K
  | _, leaf a => a
  | _, node l r => l.sum + r.sum

/-- Whether the root is hidden. -/
def hidden : {s : Shape} → Heap Bool s → Bool
  | _, leaf b => b
  | _, node l r => l.hidden || r.hidden

/-- The number of open nodes whose parent is hidden (the root, if it is open). -/
def cover : {s : Shape} → Heap Bool s → Nat
  | _, leaf b => if b then 0 else 1
  | _, node l r => if l.hidden || r.hidden then l.cover + r.cover else 1

/-- The values of these nodes, from the left. -/
def opened : {s : Shape} → Heap Bool s → Heap K s → List K
  | _, leaf b, leaf u => if b then [] else [u]
  | _, node ml mr, node l r => if ml.hidden || mr.hidden then opened ml l ++ opened mr r else [l.sum + r.sum]

/-- The first children of all inner nodes, each node before its subtrees. -/
def firsts : {s : Shape} → Heap K s → List K
  | _, leaf _ => []
  | _, node l r => l.sum :: (l.firsts ++ r.firsts)

/-- For each opened node, the entries of the table that add up to it. The entries `self` add up to the root, whose
first child is entry `next`. -/
def summands : {s : Shape} → Heap Bool s → (self : List Nat) → (next : Nat) → List (List Nat)
  | _, leaf b, self, _ => if b then [] else [self]
  | .node _ l _, node ml mr, self, next =>
    if ml.hidden || mr.hidden then summands ml [next] (next + 1) ++ summands mr (next :: self) (next + l.size)
    else [self]

end Heap

/-- Leaf number `j` holds `f j`. -/
def treeOfFn {α : Type} : (d : Nat) → (Nat → α) → Tree α d
  | 0, f => .leaf (f 0)
  | d + 1, f => .node (treeOfFn d f) (treeOfFn d fun j => f (j + 2 ^ d))

end Selection.MqomOne
