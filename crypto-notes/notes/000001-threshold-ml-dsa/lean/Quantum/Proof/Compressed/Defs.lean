import Mathlib

/-! # The chance of an event under a uniform draw -/

namespace Compressed

/-! ## Chance -/

/-- The chance of an event under the uniform draw from a finite type. -/
noncomputable def chance {Ω : Type} [Fintype Ω] (S : Set Ω) : ℚ := (S.ncard : ℚ) / Fintype.card Ω

end Compressed
