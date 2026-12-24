import Rime.Proof.Lemmas.Lift.OpenGauss

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Rime.Lemmas.RenyiNumbers

open Rime.Lemmas.LiftOpen (Qf)

noncomputable def phi (t : ℝ) : ℝ := Real.exp (-t ^ 2 / 2) / √(2 * Real.pi)

theorem phi_pos (t : ℝ) : 0 < phi t := by unfold phi; positivity

theorem phi_eq (t : ℝ) : phi t = gaussianPDFReal 0 1 t := by
  simp [phi, gaussianPDFReal, div_eq_inv_mul]

theorem integrable_phi : Integrable phi := by
  have : phi = gaussianPDFReal 0 1 := funext phi_eq
  rw [this]; exact integrable_gaussianPDFReal 0 1

theorem Qf_eq (k : ℝ) : Qf k = ∫ t in Ioi k, phi t := by
  unfold Qf
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun t => gaussianPDFReal_nonneg _ _ _)]
  simp_rw [phi_eq]

theorem hasDerivAt_phi (t : ℝ) : HasDerivAt phi (-t * phi t) t := by
  unfold phi
  have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-t) t := by
    exact (((hasDerivAt_pow 2 t).neg).div_const 2).congr_deriv (by simp; ring)
  exact ((h1.exp).div_const (√(2 * Real.pi))).congr_deriv (by ring)

theorem tendsto_phi : Tendsto phi atTop (𝓝 0) := by
  unfold phi
  have h : Tendsto (fun t : ℝ => -t ^ 2 / 2) atTop atBot := by
    have := (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (α := ℝ) two_ne_zero)).atBot_div_const
      (r := 2) two_pos
    simpa [Function.comp_def] using this
  simpa using (Real.tendsto_exp_atBot.comp h).div_const (√(2 * Real.pi))

theorem mills_id {k c : ℝ} (hk : 0 < k) (n : ℕ) (P : ℝ → ℝ)
    (hP : ∀ t, 0 < t → HasDerivAt P (t * P t - (1 + c * (t⁻¹) ^ n)) t)
    (hlim : Tendsto P atTop (𝓝 0)) :
    phi k * P k = Qf k + c * ∫ t in Ioi k, phi t * (t⁻¹) ^ n := by
  have hint : IntegrableOn (fun t => phi t * (t⁻¹) ^ n) (Ioi k) := by
    refine Integrable.mono' (integrable_phi.integrableOn.mul_const ((k⁻¹) ^ n)) ?_ ?_
    · exact (integrable_phi.aestronglyMeasurable.restrict).mul
        ((measurable_inv.pow_const n).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : k < t := ht
      have h0 : 0 < t := hk.trans ht'
      rw [Real.norm_of_nonneg (by have := phi_pos t; positivity)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (inv_anti₀ hk ht'.le) n) (phi_pos t).le
  have hd : ∀ t ∈ Ici k, HasDerivAt (fun t => -(phi t * P t))
      (phi t + c * (phi t * (t⁻¹) ^ n)) t := by
    intro t ht
    have h0 : 0 < t := hk.trans_le ht
    exact (((hasDerivAt_phi t).mul (hP t h0)).neg).congr_deriv (by ring)
  have hl : Tendsto (fun t => -(phi t * P t)) atTop (𝓝 0) := by
    simpa using (tendsto_phi.mul hlim).neg
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (integrable_phi.integrableOn.add (hint.const_mul c)) hl
  rw [integral_add integrable_phi.integrableOn (hint.const_mul c), integral_const_mul, ← Qf_eq] at hI
  linarith

theorem tail_nonneg {k : ℝ} (hk : 0 < k) (n : ℕ) : 0 ≤ ∫ t in Ioi k, phi t * (t⁻¹) ^ n :=
  setIntegral_nonneg measurableSet_Ioi fun t ht => by
    have h0 : 0 < t := hk.trans ht
    have := phi_pos t
    positivity

theorem hasDerivAt_invpow (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (t⁻¹) ^ (n + 1)) (-((n + 1 : ℝ) * (t⁻¹) ^ (n + 2))) t := by
  refine ((hasDerivAt_inv ht.ne').pow (n + 1)).congr_deriv ?_
  simp only [Nat.add_sub_cancel, ← inv_pow]
  push_cast
  ring

theorem tendsto_invpow (n : ℕ) : Tendsto (fun t : ℝ => (t⁻¹) ^ (n + 1)) atTop (𝓝 0) := by
  simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (n + 1)

def millsLo (u : ℝ) : ℝ := u - u ^ 3 + 3 * u ^ 5 - 15 * u ^ 7
def millsHi (u : ℝ) : ℝ := u - u ^ 3 + 3 * u ^ 5 - 15 * u ^ 7 + 105 * u ^ 9

theorem Qf_le_one {k : ℝ} (hk : 0 < k) : Qf k ≤ phi k * k⁻¹ := by
  have h := mills_id (c := 1) hk 2 (fun t => (t⁻¹) ^ (0 + 1)) (fun t ht => by
    refine (hasDerivAt_invpow 0 ht).congr_deriv ?_
    have e : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
    generalize t⁻¹ = u at e ⊢
    push_cast
    linear_combination (-1) * e) (tendsto_invpow 0)
  have := tail_nonneg hk 2
  simp only [zero_add, pow_one] at h
  linarith

theorem millsLo_le {k : ℝ} (hk : 0 < k) : phi k * millsLo k⁻¹ ≤ Qf k := by
  have h := mills_id (c := -105) hk 8
    (fun t => (t⁻¹) ^ (0 + 1) - (t⁻¹) ^ (2 + 1) + 3 * (t⁻¹) ^ (4 + 1) - 15 * (t⁻¹) ^ (6 + 1))
    (fun t ht => by
      refine ((((hasDerivAt_invpow 0 ht).sub (hasDerivAt_invpow 2 ht)).add
        ((hasDerivAt_invpow 4 ht).const_mul 3)).sub
        ((hasDerivAt_invpow 6 ht).const_mul 15)).congr_deriv ?_
      have e : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
      generalize t⁻¹ = u at e ⊢
      push_cast
      linear_combination (-(1 - u ^ 2 + 3 * u ^ 4 - 15 * u ^ 6)) * e)
    (by simpa using (((tendsto_invpow 0).sub (tendsto_invpow 2)).add
        ((tendsto_invpow 4).const_mul 3)).sub ((tendsto_invpow 6).const_mul 15))
  have := tail_nonneg hk 8
  simp only [zero_add, pow_one, Nat.reduceAdd] at h
  unfold millsLo
  linarith

theorem le_millsHi {k : ℝ} (hk : 0 < k) : Qf k ≤ phi k * millsHi k⁻¹ := by
  have h := mills_id (c := 945) hk 10
    (fun t => (t⁻¹) ^ (0 + 1) - (t⁻¹) ^ (2 + 1) + 3 * (t⁻¹) ^ (4 + 1) - 15 * (t⁻¹) ^ (6 + 1)
      + 105 * (t⁻¹) ^ (8 + 1))
    (fun t ht => by
      refine (HasDerivAt.add ((((hasDerivAt_invpow 0 ht).sub (hasDerivAt_invpow 2 ht)).add
        ((hasDerivAt_invpow 4 ht).const_mul 3)).sub ((hasDerivAt_invpow 6 ht).const_mul 15))
        ((hasDerivAt_invpow 8 ht).const_mul 105)).congr_deriv ?_
      have e : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
      generalize t⁻¹ = u at e ⊢
      push_cast
      linear_combination (-(1 - u ^ 2 + 3 * u ^ 4 - 15 * u ^ 6 + 105 * u ^ 8)) * e)
    (by
      simpa using Tendsto.add ((((tendsto_invpow 0).sub (tendsto_invpow 2)).add
        ((tendsto_invpow 4).const_mul 3)).sub ((tendsto_invpow 6).const_mul 15))
        ((tendsto_invpow 8).const_mul 105))
  have := tail_nonneg hk 10
  simp only [zero_add, pow_one, Nat.reduceAdd] at h
  unfold millsHi
  linarith

theorem phi_shift (k s : ℝ) : Real.exp (s * k + s ^ 2 / 2) * phi (k + s) = phi k := by
  unfold phi
  rw [← mul_div_assoc, ← Real.exp_add]
  congr 2
  ring

end Rime.Lemmas.RenyiNumbers
