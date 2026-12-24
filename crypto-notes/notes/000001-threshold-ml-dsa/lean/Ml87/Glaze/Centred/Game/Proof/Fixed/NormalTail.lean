import Ml87.Glaze.Centred.Game.Proof.Figures.SphereTails
-- A copy of `Glaze.Centred.Game.Proof.Fixed.NormalTail` at the constants of ML-DSA-87.
/-! # Masses of intervals and tails under the standard normal distribution -/
noncomputable section
namespace Glaze.Game.Fixed
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

theorem integrable_bell : Integrable fun x : ℝ => exp (-x ^ 2 / 2) :=
  (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).congr (.of_forall fun x => by simp only; congr 1; ring)

theorem normal_real (s : Set ℝ) : (gaussianReal 0 1).real s = (∫ x in s, exp (-x ^ 2 / 2)) / √(2 * π) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal
    (integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _), div_eq_inv_mul, ← integral_const_mul]
  simp [gaussianPDFReal]

theorem normal_Icc {a b : ℝ} (h : a ≤ b) : (gaussianReal 0 1).real (Icc a b) = (∫ x in a..b, exp (-x ^ 2 / 2)) / √(2 * π) := by
  rw [normal_real, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le h]

theorem root_two_pi : 2.5066 ≤ √(2 * π) ∧ √(2 * π) ≤ 2.5067 :=
  ⟨le_sqrt_of_sq_le (by linarith [pi_gt_d6]), sqrt_le_iff.2 ⟨by norm_num, by linarith [pi_lt_d6]⟩⟩

/-- The bound of Mills on the tail. -/
theorem mills {r : ℝ} (h : 0 < r) : (gaussianReal 0 1).real (Ici r) ≤ exp (-r ^ 2 / 2) / r / √(2 * π) := by
  have n : -r < 0 := by linarith
  rw [normal_real, integral_Ici_eq_integral_Ioi]
  refine div_le_div_of_nonneg_right ((setIntegral_mono_on integrable_bell.integrableOn
    ((integrableOn_exp_mul_Ioi n r).const_mul (exp (r ^ 2 / 2))) measurableSet_Ioi fun x _ => ?_).trans_eq ?_) (by positivity)
  · rw [← exp_add]; exact exp_le_exp.2 (by nlinarith [sq_nonneg (x - r)])
  · rw [integral_const_mul, integral_exp_mul_Ioi n, neg_div_neg_eq, ← mul_div_assoc, ← exp_add]
    congr 2; ring

theorem normal_neg (s : Set ℝ) : (gaussianReal 0 1).real (-s) = (gaussianReal 0 1).real s := by
  have := gaussianReal_map_neg (μ := 0) (v := 1)
  rw [neg_zero] at this
  conv_rhs => rw [← this, measureReal_def, ← Measure.neg, Measure.neg_apply]
  rfl

theorem mills_abs {r : ℝ} (h : 0 < r) : (gaussianReal 0 1).real {z | r ≤ |z|} ≤ 2 * (exp (-r ^ 2 / 2) / r / √(2 * π)) := by
  have s : {z | r ≤ |z|} ⊆ Ici r ∪ -Ici r := fun z hz => (le_abs.1 hz : r ≤ z ∨ r ≤ -z)
  have := (measureReal_mono (μ := gaussianReal 0 1) s).trans (measureReal_union_le _ _)
  rw [normal_neg] at this; linarith [mills h]

theorem normal_cell_le (c : ℝ) {h : ℝ} (h0 : 0 ≤ h) :
    (gaussianReal 0 1).real (Icc (c - h) (c + h)) ≤ 2 * h * exp (-c ^ 2 / 2 + h ^ 2 / 6 * c ^ 2) / √(2 * π) := by
  rw [normal_Icc (by linarith)]
  refine div_le_div_of_nonneg_right ((intervalIntegral.integral_mono_on (g := fun y => exp (-c ^ 2 / 2) * exp (-c * (y - c)))
    (by linarith) (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
    fun y _ => ?_).trans ?_) (by positivity)
  · rw [← exp_add]; exact exp_le_exp.2 (by nlinarith [sq_nonneg (y - c)])
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun e => exp (-c * e)) c, sub_sub_cancel_left,
      add_sub_cancel_left]
    refine (mul_le_mul_of_nonneg_left (Qty.integral_exp_flat h0 _) (by positivity)).trans_eq ?_
    rw [exp_add, neg_sq]; ring

theorem two_add_sq_le (y : ℝ) : 2 + y ^ 2 ≤ exp y + exp (-y) := by
  have a : (y / 2) ^ 2 ≤ sinh (y / 2) ^ 2 := by
    rw [← sq_abs, ← sq_abs (sinh _), abs_sinh]
    exact pow_le_pow_left₀ (abs_nonneg _) (self_le_sinh_iff.2 (abs_nonneg _)) 2
  have b := cosh_two_mul (y / 2)
  rw [cosh_sq, cosh_eq, mul_div_cancel₀ _ two_ne_zero] at b
  linarith

theorem le_normal_cell (c : ℝ) {h : ℝ} (h0 : 0 ≤ h) :
    2 * h * (1 + h ^ 2 / 6 * c ^ 2) * exp (-c ^ 2 / 2 - h ^ 2 / 2) / √(2 * π) ≤ (gaussianReal 0 1).real (Icc (c - h) (c + h)) := by
  rw [normal_Icc (by linarith)]
  refine div_le_div_of_nonneg_right (le_trans ?_ (intervalIntegral.integral_mono_on
    (f := fun y => exp (-c ^ 2 / 2 - h ^ 2 / 2) * exp (c * (c - y))) (by linarith) (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun y hy => ?_)) (by positivity)
  · have i (f : ℝ → ℝ) (hf : Continuous f) : IntervalIntegrable f volume (-h) h := hf.intervalIntegrable _ _
    have neg := intervalIntegral.integral_comp_neg (a := -h) (b := h) fun t : ℝ => exp (c * t)
    have m := intervalIntegral.integral_mono_on (by linarith) (i (fun t => 2 + c ^ 2 * t ^ 2) (by fun_prop))
      (i (fun t => exp (c * t) + exp (c * -t)) (by fun_prop)) fun t _ => by rw [← mul_pow, mul_neg]; exact two_add_sq_le _
    rw [intervalIntegral.integral_add (i _ (by fun_prop)) (i _ (by fun_prop)), intervalIntegral.integral_add (i _ (by fun_prop))
      (i _ (by fun_prop)), neg, neg_neg, intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow] at m
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left (fun e => exp (c * e)) c, sub_sub_cancel,
      sub_add_cancel_left, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [smul_eq_mul] at m
    push_cast at m
    linarith
  · rw [← exp_add]; exact exp_le_exp.2 (by nlinarith [hy.1, hy.2])

end Glaze.Game.Fixed
