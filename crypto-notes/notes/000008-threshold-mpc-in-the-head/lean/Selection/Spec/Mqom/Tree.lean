import Faest.Spec.Prob
import Selection.Spec.Mqom.Field
/-!
# Trees in which siblings add up to their parent

Such a tree is given by its leaves, and a node is the sum of the leaves below it. Nodes are named by height: leaves
have height 0, and in a tree with `2 ^ d` leaves the nodes of depth `j` have height `d - j`. The ancestor of height
`h` of leaf `i` is a second child if bit `h` of `i` is set.
-/
namespace Selection.Mqom
open Faest

inductive Tree (α : Type) : Nat → Type where
  | leaf (a : α) : Tree α 0
  | node {d : Nat} (l r : Tree α d) : Tree α (d + 1)

namespace Tree
variable {α β M : Type} {S : Sig}

def map (f : α → β) : {d : Nat} → Tree α d → Tree β d
  | _, leaf a => leaf (f a)
  | _, node l r => node (l.map f) (r.map f)

def mapM (f : α → Prog S β) : {d : Nat} → Tree α d → Prog S (Tree β d)
  | _, leaf a => do pure (leaf (← f a))
  | _, node l r => do pure (node (← l.mapM f) (← r.mapM f))

def toList : {d : Nat} → Tree α d → List α
  | _, leaf a => [a]
  | _, node l r => l.toList ++ r.toList

def get (i : Nat) : {d : Nat} → Tree α d → α
  | _, leaf a => a
  | d + 1, node l r => if i.testBit d then r.get i else l.get i

/-- The sum of `f i a` over the leaves, where leaf number `i` holds `a`. -/
def total [Add M] : {d : Nat} → Tree α d → (Nat → α → M) → M
  | _, leaf a, f => f 0 a
  | d + 1, node l r, f => l.total f + r.total fun i => f (i + 2 ^ d)

/-- The value of the root. -/
def sum : {d : Nat} → Tree K d → K
  | _, leaf a => a
  | _, node l r => l.sum + r.sum

/-- The sum of all first children of height `h`. -/
def first (h : Nat) : {d : Nat} → Tree K d → K
  | _, leaf _ => 0
  | d + 1, node l r => if h = d then l.sum else l.first h + r.first h

/-- The opened node of height `h` if leaf `i` is hidden: the sibling of the hidden node. -/
def sibling (i h : Nat) : {d : Nat} → Tree K d → K
  | _, leaf _ => 0
  | d + 1, node l r =>
    if h = d then (if i.testBit d then l.sum else r.sum)
    else if i.testBit d then r.sibling i h else l.sibling i h

/-- The sum of all children of height `h` that are on the same side as the opened node. -/
def side (i h : Nat) : {d : Nat} → Tree K d → K
  | _, leaf _ => 0
  | d + 1, node l r => if h = d then (if i.testBit d then l.sum else r.sum) else l.side i h + r.side i h

end Tree
end Selection.Mqom
