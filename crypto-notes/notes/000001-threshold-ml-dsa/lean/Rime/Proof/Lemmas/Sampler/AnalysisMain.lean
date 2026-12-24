import Rime.Proof.Lemmas.Sampler.Analysis11

open scoped BigOperators

namespace Rime.Lemmas.Sampler.Analysis

theorem SampClose.mono {num den : ℕ} {a e1 e2 d1 d2 : ℝ} (ha : 1 ≤ a) (h : SampClose num den a e1 d1)
    (he : e1 ≤ e2) (hd : d1 ≤ d2) : SampClose num den a e2 d2 := by
  refine ⟨h.1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)), fun y => (h.2 y).trans ?_⟩
  · exact mul_le_mul_of_nonneg_left he (by linarith)
  · have : 0 ≤ DV num den y := by
      unfold DV; exact div_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => (Real.exp_pos _).le)
    nlinarith

theorem rpow_bound : (87 : ℝ) / 100 / 2 ^ 96 ≤ (2 : ℝ) ^ (-96.07 : ℝ) := by
  have h1 := Real.log_two_lt_d9
  have h2 := Real.log_two_gt_d9
  rw [Real.rpow_def_of_pos (by norm_num)]
  have e : Real.log 2 * (-96.07) = -(((96 : ℕ) : ℝ) * Real.log 2) + (-(0.07 * Real.log 2)) := by push_cast; ring
  rw [e, Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have h3 : 1 - 0.07 * Real.log 2 ≤ Real.exp (-(0.07 * Real.log 2)) := by
    have := Real.add_one_le_exp (-(0.07 * Real.log 2)); linarith
  have h4 : (87 : ℝ) / 100 ≤ 1 - 0.07 * Real.log 2 := by linarith
  have : (0 : ℝ) ≤ (2 ^ 96)⁻¹ := by positivity
  calc (87 : ℝ) / 100 / 2 ^ 96 = 87 / 100 * (2 ^ 96)⁻¹ := by ring
    _ ≤ (1 - 0.07 * Real.log 2) * (2 ^ 96)⁻¹ := by gcongr
    _ ≤ Real.exp (-(0.07 * Real.log 2)) * (2 ^ 96)⁻¹ := by gcongr
    _ = (2 ^ 96)⁻¹ * Real.exp (-(0.07 * Real.log 2)) := by ring

theorem rpow23 : (1 : ℝ) / 2 ^ 23 = (2 : ℝ) ^ (-23 : ℝ) := by
  rw [Real.rpow_neg (by norm_num), one_div]; norm_num

theorem theoremS_j0 (num den : ℕ) (h0 : 0 < den) (h1 : den ≤ 4 * num) (h2 : num ≤ 496 * den) :
    SampClose num den 16384 ((2 : ℝ) ^ (-96.07 : ℝ)) ((2 : ℝ) ^ (-23 : ℝ)) :=
  SampClose.mono (by norm_num) (J0.main ⟨h0, h1, h2⟩) rpow_bound rpow23.le

end Rime.Lemmas.Sampler.Analysis
