import LowerBounds.Reject.Rests.Proof.PointKeep
/-! # The function `u` is a mixture of falling exponentials of the square -/
noncomputable section
namespace LowerBounds.Reject.Rests.Keep
open MeasureTheory ProbabilityTheory Real Set
open LowerBounds.Reject.Masked Point
open scoped ENNReal

/-- The substitution of Cauchy and Schlömilch. -/
theorem fold {c : ℝ} (hc : 0 ≤ c) :
    2 * ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(x - c / x) ^ 2 / 2)) = ENNReal.ofReal √(2 * π) := by
  have e0 : ∀ y : ℝ, -y ^ 2 / 2 = -(1 / 2) * y ^ 2 := fun y => by ring
  have ig := integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
  have e1 : √(π / (1 / 2)) = √(2 * π) := by congr 1; ring
  rcases hc.eq_or_lt with rfl | hc
  · simp only [zero_div, sub_zero, e0]
    rw [← ofReal_integral_eq_lintegral_ofReal ig.integrableOn (ae_of_all _ fun _ => (exp_pos _).le), integral_gaussian_Ioi, e1,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    congr 1; ring
  have d1 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => c / x) (-(c / x ^ 2)) x := fun x hx =>
    ((hasDerivAt_inv (ne_of_gt hx)).const_mul c).congr_deriv (by ring)
  have s1 := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi (fun x hx => (d1 x hx).hasDerivWithinAt)
    (fun x (hx : 0 < x) y (hy : 0 < y) h => by
      rw [div_eq_div_iff hx.ne' hy.ne'] at h; exact (mul_left_cancel₀ hc.ne' h).symm)
    fun x => ENNReal.ofReal (exp (-(x - c / x) ^ 2 / 2))
  have s2 := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun x hx => ((hasDerivAt_id' x).sub (d1 x hx)).hasDerivWithinAt)
    (StrictMonoOn.injOn fun x (hx : 0 < x) y _ h => sub_lt_sub h
      (div_lt_div_of_pos_left hc hx h))
    fun y => ENNReal.ofReal (exp (-y ^ 2 / 2))
  have im1 : (fun x => c / x) '' Ioi (0 : ℝ) = Ioi 0 := Subset.antisymm (image_subset_iff.2 fun x hx => div_pos hc hx)
    fun y (hy : 0 < y) => ⟨c / y, div_pos hc hy, by field_simp⟩
  have im2 : ((fun x : ℝ => x) - fun x => c / x) '' Ioi (0 : ℝ) = univ := eq_univ_of_forall fun y => by
    have h1 : √(y ^ 2 + 4 * c) ^ 2 = y ^ 2 + 4 * c := sq_sqrt (by positivity)
    have h2 : |y| < √(y ^ 2 + 4 * c) := lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
    have h3 : 0 < (y + √(y ^ 2 + 4 * c)) / 2 := by linarith [neg_abs_le y]
    refine ⟨_, h3, ?_⟩
    simp only [Pi.sub_apply]
    rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', eq_div_iff h3.ne']
    linarith
  rw [im1] at s1
  rw [im2, Measure.restrict_univ] at s2
  simp only [e0] at s2
  rw [← ofReal_integral_eq_lintegral_ofReal ig (ae_of_all _ fun _ => (exp_pos _).le), integral_gaussian, e1] at s2
  rw [s2, two_mul]
  nth_rw 2 [s1]
  rw [← lintegral_add_left (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  simp only [Pi.sub_apply, ← e0]
  rw [show c / x - c / (c / x) = -(x - c / x) by field_simp; ring, neg_sq, abs_neg, sub_neg_eq_add,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), ENNReal.ofReal_add zero_le_one (by positivity), add_mul,
    ENNReal.ofReal_one, one_mul]

/-- The absolute value of a standard normal. -/
def fold2 : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal (2 / √(2 * π) * exp (-x ^ 2 / 2))

instance : SFinite fold2 := by unfold fold2; infer_instance

theorem levy {c : ℝ} (hc : 0 ≤ c) : ∫⁻ x, ENNReal.ofReal (exp (-(c ^ 2 / (2 * x ^ 2)))) ∂fold2 = ENNReal.ofReal (exp (-c)) := by
  have hp : 0 < √(2 * π) := by positivity
  rw [fold2, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    setLIntegral_congr_fun measurableSet_Ioi (g := fun x => ENNReal.ofReal (exp (-c) / √(2 * π)) *
      (2 * ENNReal.ofReal (exp (-(x - c / x) ^ 2 / 2)))) fun x (hx : 0 < x) => ?_,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, fold hc,
    ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hp.ne']
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← exp_add,
    show -x ^ 2 / 2 + -(c ^ 2 / (2 * x ^ 2)) = -c + -(x - c / x) ^ 2 / 2 by field_simp; ring, exp_add]
  congr 1; ring

/-- The rate of one exponential of the mixture. -/
def rate (q : (ℝ × ℝ) × ℝ) : ℝ := 1 / 2 + ((q.1.1 + q.1.2) / 2) ^ 2 / (2 * q.2 ^ 2)

theorem rate_nonneg (q : (ℝ × ℝ) × ℝ) : 0 ≤ rate q := by unfold rate; positivity

theorem measurable_rate : Measurable rate := by unfold rate; fun_prop

theorem keep_rates {K χ : ℝ} (hK : 0 ≤ K) (hχ : 0 ≤ χ) : ENNReal.ofReal (keep K χ) = ENNReal.ofReal (1 / tail K ^ 2) *
    ∫⁻ q, ENNReal.ofReal (exp (-(rate q * χ ^ 2))) ∂((upper K).prod (upper K)).prod fold2 := by
  rw [keep_mix, lintegral_prod (fun q => ENNReal.ofReal (exp (-(rate q * χ ^ 2))))
    (measurable_rate.mul_const _).neg.exp.ennreal_ofReal.aemeasurable]
  congr 1
  refine lintegral_congr_ae ((ae_upper K).mono fun p hp => ?_)
  have h0 : 0 ≤ (p.1 + p.2) / 2 * χ := mul_nonneg (by linarith [hp.1, hp.2]) hχ
  simp only
  rw [sub_eq_add_neg, exp_add, ENNReal.ofReal_mul (exp_pos _).le, ← levy h0, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, rate]
  congr 2; ring

end LowerBounds.Reject.Rests.Keep
