import Rime.Proof.Lemmas.Renyi.NumMills

open MeasureTheory ProbabilityTheory Set

namespace Rime.Lemmas.RenyiNumbers

open Rime.Lemmas.LiftOpen (Qf)

noncomputable def ps (t : ℝ) : ℝ := phi t - t * Qf t

noncomputable def ratF (k s : ℝ) : ℝ :=
  (k + s)⁻¹ - k⁻¹ + k⁻¹ ^ 3 - 3 * k⁻¹ ^ 5 + 15 * k⁻¹ ^ 7
    + s * (k⁻¹ ^ 2 - 3 * k⁻¹ ^ 4 + 15 * k⁻¹ ^ 6)

theorem ps_le {k : ℝ} (hk : 0 < k) :
    ps k ≤ phi k * (k⁻¹ ^ 2 - 3 * k⁻¹ ^ 4 + 15 * k⁻¹ ^ 6) := by
  have h := mul_le_mul_of_nonneg_left (millsLo_le hk) hk.le
  have e : k * k⁻¹ = 1 := mul_inv_cancel₀ hk.ne'
  unfold ps
  unfold millsLo at h
  generalize k⁻¹ = u at h e ⊢
  have : k * (phi k * (u - u ^ 3 + 3 * u ^ 5 - 15 * u ^ 7))
      = phi k * (1 - u ^ 2 + 3 * u ^ 4 - 15 * u ^ 6) := by
    linear_combination phi k * (1 - u ^ 2 + 3 * u ^ 4 - 15 * u ^ 6) * e
  linarith

theorem phi_le_exp (k : ℝ) : phi k ≤ Real.exp (-k ^ 2 / 2) * (7978847 / 10000000 / 2) := by
  have h : (2506628 / 1000000 : ℝ) ≤ √(2 * Real.pi) :=
    Real.le_sqrt_of_sq_le (by have := Real.pi_gt_d6; norm_num at this ⊢; linarith)
  unfold phi
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (inv_anti₀ (by norm_num) h).trans (by norm_num)

end Rime.Lemmas.RenyiNumbers
