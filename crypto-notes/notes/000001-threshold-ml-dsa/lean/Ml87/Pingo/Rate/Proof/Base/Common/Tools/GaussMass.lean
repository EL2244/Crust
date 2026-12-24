import Ml87.Glaze.Common.Tools.GaussMass
-- A copy of `Common.Tools.GaussMass`, cut to what is used here.
/-! # The normalising sum of the discrete Gaussian on ℤ at different centres -/
noncomputable section
open Real
open scoped ENNReal
namespace Common.Gauss

/-- Above the smoothing width the normalising sum barely depends on the centre:
`(1 - δ)/(1 + δ) ≤ θ_s(c)/θ_s(0) ≤ 1`. -/
theorem theta_ratio_mem {a s : ℝ} (ha : 0 < a) (has : a ≤ s) (c : ℝ) :
    (1 - delta a) / (1 + delta a) ≤ theta s c / theta s 0 ∧ theta s c / theta s 0 ≤ 1 := by
  have hs : 0 < s := ha.trans_le has
  have h0 := theta_pos hs 0
  have hd := delta_nonneg a
  have hc : 0 < s * √(2 * π) := by positivity
  refine ⟨?_, (div_le_one h0).2 (theta_le_zero hs c)⟩
  rw [div_le_div_iff₀ (by linarith) h0]
  by_cases h1 : delta a ≤ 1
  · calc (1 - delta a) * theta s 0 ≤ (1 - delta a) * (s * √(2 * π) * (1 + delta a)) := by
          exact mul_le_mul_of_nonneg_left (theta_mem ha has 0).2 (by linarith)
      _ = s * √(2 * π) * (1 - delta a) * (1 + delta a) := by ring
      _ ≤ _ := by gcongr; exact (theta_mem ha has c).1
  · have := theta_pos hs c
    nlinarith

end Common.Gauss
