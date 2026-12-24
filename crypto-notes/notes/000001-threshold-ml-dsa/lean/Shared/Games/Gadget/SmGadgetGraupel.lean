import Mathlib

open Matrix Finset Polynomial

namespace Shared.FlRgSmGraupel.Gadget.Fresh

section Ring
set_option linter.unusedSectionVars false
variable {n : ℕ} [NeZero n] {K : Type*} [CommRing K]

def nega (D : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  fun i j => if j ≤ i then D (i - j) else -D (i - j)

def rmul (a b : Fin n → K) : Fin n → K := nega a *ᵥ b

end Ring

abbrev Q : ℕ := 8380417

instance : Fact Q.Prime := ⟨by norm_num [Q]⟩

end Shared.FlRgSmGraupel.Gadget.Fresh
