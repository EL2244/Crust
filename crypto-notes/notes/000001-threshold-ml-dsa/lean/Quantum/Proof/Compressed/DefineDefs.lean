import Quantum.Proof.Compressed.Defs

/-! # Databases

A database holds a value for some cells of a table. It is the classical picture behind the compressed oracle. -/

open Classical

namespace Compressed

/-! ## Databases and their operations -/

/-- A database D holds a value for some cells. -/
abbrev DB (C V : Type) := C → Option V

variable {C V W : Type} {K : ℕ}

/-- D[j -> u]. -/
noncomputable def DB.put (D : DB C V) (j : C) (u : V) : DB C V := Function.update D j (some u)

/-- D - j. -/
noncomputable def DB.drop (D : DB C V) (j : C) : DB C V := Function.update D j none

/-- D has at most s cells. -/
def DB.AtMost (D : DB C V) (s : ℕ) : Prop := Set.encard {c | D c ≠ none} ≤ s

/-- D' holds each cell of D, with the same value. -/
def DB.Within (D D' : DB C V) : Prop := ∀ c u, D c = some u → D' c = some u

end Compressed
