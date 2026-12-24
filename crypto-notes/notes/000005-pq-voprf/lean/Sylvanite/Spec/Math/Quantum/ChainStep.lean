import Sylvanite.Spec.Lemmas.Math.Quantum.ChainStep
/-! Top-down resolution: rules for choosing among preimages, the digest expected at each node and the leaf under a root. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk
open Privacy Quantum Function
variable {St Wit Coins Msg Part Leaf X D : Type} [Fintype X] [Nonempty X]
  {P : Iop St Wit Coins Msg Part Leaf X} {a : ℕ}
/-! ### Top-down resolution -/

/-- A rule that names an element of each non-empty set, such as the least one. -/
structure Pick (α : Type) where
  pick : Set α → Option α
  mem : ∀ s x, pick s = some x → x ∈ s
  some : ∀ s x, x ∈ s → pick s ≠ none

variable (pn : Pick (D × D)) (pl : Pick Leaf) (H : HTab St Msg Leaf D)
/-- The digest expected at node `i` under the root `rt`. -/
def expect (rt : D) (i : ℕ) : Option D :=
  if i ≤ 1 then some rt else (expect rt (i / 2)).bind fun d =>
    (pn.pick {ab | H (.node (i / 2) ab.1 ab.2) = some d}).map fun ab =>
      if i % 2 = 0 then ab.1 else ab.2
  decreasing_by omega

/-- The leaf at position `i` under the root `rt`. -/
def resolve (logN : ℕ) (rt : D) (i : ℕ) : Option Leaf :=
  (expect pn H rt (2 ^ logN + i)).bind fun d =>
    pl.pick {v | H (.leaf (2 ^ logN + i) v) = some d}

end Sylvanite.Nizk
