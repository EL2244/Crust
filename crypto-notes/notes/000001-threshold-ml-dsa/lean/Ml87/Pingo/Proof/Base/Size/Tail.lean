import Ml87.Pingo.Proof.Base.Size.Cheater
-- A copy of `Pingo.Bound.Proof.Size.Tail`, cut to what is used here.
/-! # The moment generating functions of the scores -/
set_option exponentiation.threshold 400
noncomputable section
namespace Pingo.Bound.Size
open MeasureTheory ProbabilityTheory Real Set Common Glaze Pingo.Coin Pingo.Scores Pingo.Relation
open scoped ENNReal NNReal

/-- `e^{t x}`. -/
def rise (t : ℝ) (x : ℤ) : ℝ≥0∞ := .ofReal (exp (t * x))

variable {t : ℝ}

lemma rise_mono (h : 0 ≤ t) : Monotone (rise t) := fun _ _ c =>
  ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonneg_left (Int.cast_le.2 c) h))

lemma rise_add (x y : ℤ) : rise t (x + y) = rise t x * rise t y := by
  rw [rise, rise, rise, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, Int.cast_add, mul_add]

lemma rise_floor (h : 0 ≤ t) (y : ℝ) : rise t ⌊y⌋ ≤ .ofReal (exp (t * y)) :=
  ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonneg_left (Int.floor_le y) h))

lemma mean_rise (p : PMF ℤ) (n : ℕ) : mean (sumOf p n) (rise t) = mean p (rise t) ^ n := by
  induction n with
  | zero => simp [sumOf, each, rise]
  | succ n ih => simp only [mean_sumOf, rise_add, mean_mul, mean_mul_const, ih, pow_succ']

lemma rounded_rise (h : 0 ≤ t) (μ : ℝ) (v : ℝ≥0) : rounded μ v (rise t) ≤ .ofReal (exp (μ * t + v * t ^ 2 / 2 + t)) := by
  rw [rounded, ← lintegral_exp]
  refine (setLIntegral_mono' measurableSet_Icc fun u hu => lintegral_mono fun y => (rise_floor h _).trans
    (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (show _ ≤ t * y + t by nlinarith [hu.2])))).trans ?_
  simp

lemma proj_exp (s : ℝ) : ∫⁻ ω, .ofReal (exp (s * ω)) ∂projLaw 256 1 ≤ .ofReal (1.01 * exp (s ^ 2 / 508)) := by
  have v0 : (254⁻¹ : ℝ≥0) ≠ 0 := by simp
  have r : √(2 * π * (254⁻¹ : ℝ≥0)) ≤ 0.1573 := sqrt_le_iff.2 ⟨by norm_num, by push_cast; linarith [pi_lt_d4]⟩
  have r0 : 0 < √(2 * π * (254⁻¹ : ℝ≥0)) := sqrt_pos.2 (by push_cast; positivity)
  have e := lintegral_exp 0 254⁻¹ s 0
  rw [gaussianReal_of_var_ne_zero _ v0, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)] at e
  refine (lintegral_proj 127 (by fun_prop)).trans_le ((mul_le_mul' (ENNReal.ofReal_le_ofReal wallis_le)
    ((setLIntegral_mono' measurableSet_Ioo (g := fun x => .ofReal 0.1573 * (gaussianPDF 0 254⁻¹ x * .ofReal (exp (s * x + 0))))
      fun x hx => ?_).trans (setLIntegral_le_lintegral _ _))).trans ?_)
  · rw [add_zero, ← mul_assoc, gaussianPDF, ← ENNReal.ofReal_mul (p := 0.1573) (by norm_num)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have a : (1 - x ^ 2) ^ 127 ≤ exp (-(x - 0) ^ 2 / (2 * (254⁻¹ : ℝ≥0))) := by
      rw [show -(x - 0) ^ 2 / (2 * ((254⁻¹ : ℝ≥0) : ℝ)) = (127 : ℕ) * -x ^ 2 by push_cast; ring, exp_nat_mul]
      exact pow_le_pow_left₀ (by nlinarith [hx.1, hx.2]) (by linarith [add_one_le_exp (-x ^ 2)]) _
    rw [gaussianPDFReal, ← mul_assoc]
    exact a.trans (le_mul_of_one_le_left (exp_pos _).le (by rwa [← div_eq_mul_inv, one_le_div r0]))
  · rw [lintegral_const_mul _ (by fun_prop)]
    erw [e]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      show 0 * s + ((254⁻¹ : ℝ≥0) : ℝ) * s ^ 2 / 2 + 0 = s ^ 2 / 508 by push_cast; ring]
    exact ENNReal.ofReal_le_ofReal (by linarith [exp_pos (s ^ 2 / 508)])

end Pingo.Bound.Size
