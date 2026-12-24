import Common.Tools.GaussTheta
open Common.Gauss
noncomputable section
namespace Cost.Grid
open Classical
open scoped ENNReal

theorem delta_two_small' : delta 2 ≤ 1 / 100 := by
  have h : (2 : ℝ) ^ (-(112.9 : ℝ)) ≤ (2 : ℝ) ^ (-((7 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [Real.rpow_neg (x := 2) (by norm_num) ((7 : ℕ) : ℝ), Real.rpow_natCast] at h
  refine delta_two_le.trans (h.trans (by norm_num))

end Cost.Grid
