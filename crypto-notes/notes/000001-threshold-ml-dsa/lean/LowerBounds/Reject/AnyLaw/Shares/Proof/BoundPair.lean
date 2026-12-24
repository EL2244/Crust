import LowerBounds.Reject.AnyLaw.Statement
/-! # Variances, pairs of draws and Hölder's inequality -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Shares.Join
open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal NNReal

variable {X : Type} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem memLp_of {h : X → ℝ} (hm : Measurable h) (fin : ∫⁻ y, ENNReal.ofReal (h y ^ 2) ∂ν ≠ ∞) : MemLp h 2 ν := by
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  exact ⟨(hm.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).2 fin.lt_top⟩

/-- The mean square about any point is the variance plus the squared distance of the mean. -/
theorem split {h : X → ℝ} (hL : MemLp h 2 ν) (c : ℝ) :
    ∫⁻ y, ENNReal.ofReal ((h y - c) ^ 2) ∂ν = ENNReal.ofReal (Var[h; ν]) + ENNReal.ofReal ((∫ y, h y ∂ν - c) ^ 2) := by
  have h1 : MemLp (fun y => h y - c) 2 ν := hL.sub (memLp_const c)
  have h2 := variance_eq_sub h1
  rw [variance_sub_const hL.aestronglyMeasurable, integral_sub (hL.integrable one_le_two) (integrable_const c)] at h2
  rw [← ofReal_integral_eq_lintegral_ofReal h1.integrable_sq (ae_of_all _ fun _ => sq_nonneg _),
    ← ENNReal.ofReal_add (variance_nonneg _ _) (sq_nonneg _), h2]
  simp

/-- Two independent draws differ in mean square by twice the variance. -/
theorem pair_eq {h : X → ℝ} (hL : MemLp h 2 ν) :
    ∫⁻ y, ∫⁻ y', ENNReal.ofReal ((h y - h y') ^ 2) ∂ν ∂ν = 2 * ENNReal.ofReal (Var[h; ν]) := by
  have e : ∀ y, ∫⁻ y', ENNReal.ofReal ((h y - h y') ^ 2) ∂ν =
      ENNReal.ofReal (Var[h; ν]) + ENNReal.ofReal ((h y - ∫ y, h y ∂ν) ^ 2) := fun y => by
    rw [← neg_sub (∫ y, h y ∂ν), neg_sq, ← split ν hL]
    exact lintegral_congr fun y' => by rw [← neg_sub, neg_sq]
  simp_rw [e]
  rw [lintegral_add_left measurable_const, split ν hL]
  simp [two_mul]

theorem pair_le {h : X → ℝ} (hm : Measurable h) (c : ℝ) :
    ∫⁻ y, ∫⁻ y', ENNReal.ofReal ((h y - h y') ^ 2) ∂ν ∂ν ≤ 2 * ∫⁻ y, ENNReal.ofReal ((h y - c) ^ 2) ∂ν := by
  by_cases fin : ∫⁻ y, ENNReal.ofReal ((h y - c) ^ 2) ∂ν = ∞
  · rw [fin]; simp
  have hL : MemLp h 2 ν := by
    convert (memLp_of ν (hm.sub_const c) fin).add (memLp_const c) using 1
    funext y; simp
  rw [pair_eq ν hL, split ν hL]
  exact mul_le_mul_right le_self_add _

theorem bernoulli (y : ℝ≥0∞) (T : ℕ) : 1 ≤ (1 - y) ^ T + T * y := by
  induction T with
  | zero => simp
  | succ T ih =>
    have h : (1 - y) ^ T ≤ (1 - y) ^ (T + 1) + y := by
      calc (1 - y) ^ T = (1 - y) ^ T * 1 := (mul_one _).symm
        _ ≤ (1 - y) ^ T * ((1 - y) + y) := mul_le_mul_right le_tsub_add _
        _ ≤ _ := by
          rw [mul_add, ← pow_succ]
          exact add_le_add_right (mul_le_of_le_one_left' (pow_le_one' tsub_le_self _)) _
    refine ih.trans ((add_le_add_left h _).trans_eq ?_)
    push_cast; ring

/-- A pointwise bound by a product passes to the product of the means, with a loss that is linear in `y`. -/
theorem holder {T : ℕ} (hT : 0 < T) {A : Fin T → X → ℝ≥0∞} (hA : ∀ j, Measurable (A j)) {y : X → ℝ≥0∞} (hy : Measurable y)
    (κ c : ℝ≥0∞) (h : ∀ᵐ x ∂ν, κ * (1 - y x) ^ T ≤ c * ∏ j, A j x) :
    κ ≤ c * ∏ j, ∫⁻ x, A j x ∂ν + κ * (T * ∫⁻ x, y x ∂ν) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hp : (0 : ℝ) ≤ 1 / T := by positivity
  have back : ∀ a : ℝ≥0∞, (a ^ T) ^ (1 / T : ℝ) = a := fun a => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel hT'.ne', ENNReal.rpow_one]
  have fwd : ∀ a : ℝ≥0∞, (a ^ (1 / T : ℝ)) ^ T = a := fun a => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div_mul_cancel hT'.ne', ENNReal.rpow_one]
  have h1 : κ ^ (1 / T : ℝ) * (1 - ∫⁻ x, y x ∂ν) ≤ (c * ∏ j, ∫⁻ x, A j x ∂ν) ^ (1 / T : ℝ) := by
    have h2 : 1 - ∫⁻ x, y x ∂ν ≤ ∫⁻ x, (1 - y x) ∂ν := by
      rw [tsub_le_iff_right, ← lintegral_add_right _ hy]
      exact le_trans (by simp) (lintegral_mono (f := fun _ => 1) fun x => le_tsub_add)
    refine (mul_le_mul_right h2 _).trans ?_
    rw [← lintegral_const_mul (f := fun x => 1 - y x) _ (by exact measurable_const.sub hy), ENNReal.mul_rpow_of_nonneg _ _ hp,
      ← ENNReal.prod_rpow_of_nonneg hp]
    refine le_trans (lintegral_mono_ae (g := fun x => c ^ (1 / T : ℝ) * ∏ j, A j x ^ (1 / T : ℝ))
      (h.mono fun x hx => ?_)) ?_
    · have := ENNReal.rpow_le_rpow hx hp
      rwa [ENNReal.mul_rpow_of_nonneg _ _ hp, back, ENNReal.mul_rpow_of_nonneg _ _ hp,
        ← ENNReal.prod_rpow_of_nonneg hp] at this
    · rw [lintegral_const_mul _ (Finset.measurable_prod _ fun j _ => (hA j).pow_const _)]
      refine mul_le_mul_right (ENNReal.lintegral_prod_norm_pow_le _ (fun j _ => (hA j).aemeasurable) ?_ fun _ _ => hp) _
      simp [mul_inv_cancel₀ hT'.ne']
  have h3 := pow_le_pow_left' h1 T
  rw [mul_pow, fwd, fwd] at h3
  calc κ = κ * 1 := (mul_one _).symm
    _ ≤ κ * ((1 - ∫⁻ x, y x ∂ν) ^ T + T * ∫⁻ x, y x ∂ν) := mul_le_mul_right (bernoulli _ _) _
    _ ≤ _ := by rw [mul_add]; exact add_le_add_left h3 _

end LowerBounds.Reject.AnyLaw.Shares.Join
