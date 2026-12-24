import Ml87.Glaze.Common.Lattice
-- A copy of `Common.Tools.LatticeSplit`, cut to what is used here.
/-! # Positive definite precisions and quadratic forms under linear maps -/
noncomputable section
namespace Common.Lattice
open Finset Matrix
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem PD.isUnit_det {P : Matrix ι ι ℝ} (hP : PD P) : IsUnit P.det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  intro x y hxy
  by_contra h
  have := hP.pos (x - y) (sub_ne_zero.mpr h)
  simp [form, mulVec_sub, hxy] at this

theorem form_mulVec (P : Matrix κ κ ℝ) (A : Matrix κ ι ℝ) (v : ι → ℝ) :
    form P (A *ᵥ v) = form (Aᵀ * P * A) v := by
  unfold form
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]

end Common.Lattice
