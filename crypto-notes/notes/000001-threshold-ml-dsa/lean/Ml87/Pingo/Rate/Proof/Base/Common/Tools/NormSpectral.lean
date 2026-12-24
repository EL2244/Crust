import Mathlib
-- A copy of `Common.Tools.NormSpectral`, cut to what is used here.
/-! # The Euclidean norm of complex vectors -/
noncomputable section
namespace Common.Spectral
open Classical
variable {n m : ℕ}

def l2 (x : Fin m → ℂ) : ℝ := √(∑ i, ‖x i‖ ^ 2)
theorem l2_eq (x : Fin m → ℂ) : l2 x = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin m))‖ := by
  rw [EuclideanSpace.norm_eq]; rfl
theorem l2_add (x y : Fin m → ℂ) : l2 (x + y) ≤ l2 x + l2 y := by
  simp only [l2_eq, WithLp.toLp_add]; exact norm_add_le _ _
end Common.Spectral
