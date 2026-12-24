import Ml87.Glaze.Groups.Proof.Figures.Plan
-- A copy of `Ml87.Glaze.Joined.Proof.Figures.Free` for keys on small groups.
/-! # The transform of a widened score -/
noncomputable section
namespace Glaze.Game.Joined.Qty
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical Glaze.Game.Qty
open Finset hiding image

theorem free_eq (L : Line) : free L = (Measure.pi fun _ : Fin 257 => gaussianReal 0 1).map fun x => L.Ct + ∑ i, (-((if i = 0 then L.B else 0) * x i) - L.t * x i ^ 2 / 2) := by
  have := chiLaw_prob (n := 257) (by norm_num)
  have := sphereLaw_prob (n := 257) (by norm_num)
  have e : free L = (stdGaussian (Vec 257)).map fun g => L.Ct - L.B * g 0 - L.t * ‖g‖ ^ 2 / 2 := by
    rw [← polar 257 (by norm_num), Measure.map_map (by fun_prop) (by fun_prop), free]
    refine Measure.map_congr ((Measure.quasiMeasurePreserving_snd.ae (sphereLaw_ae_norm 257)).mono fun p hp => ?_)
    simp only [Function.comp, norm_smul, hp, mul_one, Real.norm_eq_abs, sq_abs, PiLp.smul_apply, smul_eq_mul]; ring
  rw [e, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext x
  simp only [Function.comp, EuclideanSpace.real_norm_sq_eq, sum_sub_distrib, sum_neg_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, ← sum_div, ← mul_sum]
  ring
instance (L : Line) : IsProbabilityMeasure (free L) := by rw [free_eq]; exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
/-- One coordinate. -/
theorem one_coordinate {s t : ℝ} (A : 0 < 1 + s * t) (k w : ℝ) : let f (x : ℝ) := Complex.exp ((s + w * Complex.I) * (-(k * x) - t * x ^ 2 / 2 : ℝ))
    Integrable f (gaussianReal 0 1) ∧ ‖∫ x, f x ∂gaussianReal 0 1‖ ≤
      exp (-(log (1 + s * t) / 2) + (s ^ 2 * k ^ 2 / (2 * (1 + s * t)) - k ^ 2 * w ^ 2 / (2 * ((1 + s * t) * ((1 + s * t) ^ 2 + (w * t) ^ 2))))) := by
  intro f
  set b : ℂ := -((1 + (s + w * Complex.I) * t) / 2) with hb
  have re : b.re = -((1 + s * t) / 2) := by simp [hb]
  have b0 : b.re < 0 := by rw [re]; linarith
  have e (x : ℝ) : gaussianPDFReal 0 1 x • f x = ((√(2 * π))⁻¹ : ℝ) * Complex.exp (b * x ^ 2 + -((s + w * Complex.I) * k) * x + 0) := by
    simp only [gaussianPDFReal, f, NNReal.coe_one, mul_one, sub_zero, Complex.real_smul, hb]
    push_cast
    rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  constructor
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF ..) (.of_forall fun _ => gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF, e]
    exact (integrable_cexp_quadratic' b0 _ _).const_mul _
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [e]
    rw [integral_const_mul, integral_cexp_quadratic b0, norm_mul, norm_mul, Complex.norm_exp, exp_add, ← mul_assoc]
    have n : (1 + s * t) / 2 ≤ ‖b‖ := by have := Complex.abs_re_le_norm b; rwa [re, abs_neg, abs_of_pos (by positivity)] at this
    refine mul_le_mul ?_ (le_of_eq (congrArg _ ?_)) (exp_pos _).le (exp_pos _).le
    · rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real, norm_div, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg pi_pos.le, ← sqrt_eq_rpow, exp_neg, exp_half, exp_log A, ← sqrt_inv, ← sqrt_inv, ← sqrt_mul (by positivity)]
      refine sqrt_le_sqrt ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left pi_pos.le (by positivity) n) (by positivity)).trans_eq ?_)
      field_simp
    · have z : 0 < (1 + s * t) ^ 2 + (w * t) ^ 2 := by positivity
      have q : Complex.normSq (4 * b) = 4 * ((1 + s * t) ^ 2 + (w * t) ^ 2) := by simp [hb, Complex.normSq_apply]; ring
      rw [zero_sub, Complex.neg_re, Complex.div_re, q]
      simp [hb, sq]
      field_simp; ring
theorem transform : Transform := fun L s _ A => by
  have one (w : ℝ) (i : Fin 257) := one_coordinate A (if i = 0 then L.B else 0) w
  have e (w : ℝ) (x : Fin 257 → ℝ) : Complex.exp ((s + w * Complex.I) * (L.Ct + ∑ i, (-((if i = 0 then L.B else 0) * x i) - L.t * x i ^ 2 / 2) : ℝ)) =
      Complex.exp ((s + w * Complex.I) * L.Ct) * ∏ i, Complex.exp ((s + w * Complex.I) * (-((if i = 0 then L.B else 0) * x i) - L.t * x i ^ 2 / 2 : ℝ)) := by
    rw [← Complex.exp_sum, ← Complex.exp_add, ← mul_sum, ← mul_add, Complex.ofReal_add, Complex.ofReal_sum]
  have bound (w : ℝ) : ‖∫ y : ℝ, Complex.exp ((s + w * Complex.I) * y) ∂free L‖ ≤
      exp (logMgf L s - L.B ^ 2 * w ^ 2 / (2 * ((1 + s * L.t) * ((1 + s * L.t) ^ 2 + (w * L.t) ^ 2)))) := by
    rw [free_eq, integral_map (by fun_prop) (by fun_prop)]
    simp only [e]
    rw [integral_const_mul, integral_fintype_prod_eq_prod (fun i (y : ℝ) => Complex.exp ((s + w * Complex.I) * (-((if i = 0 then L.B else 0) * y) - L.t * y ^ 2 / 2 : ℝ))),
      norm_mul, norm_exp_line, norm_prod]
    refine (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (one w i).2) (exp_pos _).le).trans_eq ?_
    rw [← exp_sum, ← exp_add, sum_add_distrib, sum_const, sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp), logMgf]
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, if_true]
    congr 1; push_cast; ring
  have i : Integrable (fun y => exp (s * y)) (free L) := by
    have : Integrable (fun y : ℝ => Complex.exp ((s + (0 : ℝ) * Complex.I) * y)) (free L) := by
      rw [free_eq, integrable_map_measure (by fun_prop) (by fun_prop)]
      simp only [Function.comp_def, e]
      exact (Integrable.fintype_prod (f := fun i (y : ℝ) => Complex.exp ((s + (0 : ℝ) * Complex.I) * (-((if i = 0 then L.B else 0) * y) - L.t * y ^ 2 / 2 : ℝ))) fun i => (one 0 i).1).const_mul _
    simpa only [norm_exp_line] using this.norm
  refine ⟨i, ?_, bound⟩
  have := bound 0
  rw [show (fun y : ℝ => Complex.exp ((s + (0 : ℝ) * Complex.I) * y)) = fun y : ℝ => (exp (s * y) : ℂ) from funext fun y => by simp, integral_complex_ofReal, Complex.norm_real] at this
  simpa using (le_abs_self _).trans this

/-! ## Tails by the transform -/
theorem inversion : Inversion := by
  intro L μ _ h n y t t0 h1 ht hi
  have A : 0 < 1 + t * L.t := by positivity
  obtain ⟨i, -, bound⟩ := transform L t t0 A
  have s2 : 0 < h * Prem.s2 := mul_pos (Nat.cast_pos.2 h1) (Prem.Grid.r2_pos.trans_le Prem.Grid.r2_le)
  set s := √(h * Prem.s2) with hs
  have s0 : 0 < s := sqrt_pos.2 s2
  let m := (Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin h => free L)
  let S (p : (Fin n → ℝ) × (Fin h → ℝ)) : ℝ := ∑ i, p.1 i + ∑ i, p.2 i
  have hS : Measurable S := by fun_prop
  have iS : Integrable (fun p => exp (t * S p)) m := by
    simpa only [S, mul_add, exp_add] using (integrable_exp_sum μ n hi).mul_prod (integrable_exp_sum (free L) h i)
  have hp := measurable_gaussianPDF (-s ^ 2 / 2) (s ^ 2).toNNReal
  have point (p) : gaussianReal (-s ^ 2 / 2) (s ^ 2).toNNReal (Set.Ici (y - S p)) = ∫⁻ x in Set.Ici y, gaussianPDF (-s ^ 2 / 2) (s ^ 2).toNNReal (x - S p) := by
    rw [gaussianReal_apply _ (by simpa using s0.ne'), ← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici, ← lintegral_sub_right_eq_self _ (S p)]
    refine lintegral_congr fun x => ?_
    simp only [Set.indicator_apply, Set.mem_Ici, sub_le_sub_iff_right]
  set K : ℝ := exp (s ^ 2 * (t ^ 2 - t) / 2) / π * ∫ w in Set.Ioi (0 : ℝ), exp (-(s * w) ^ 2 / 2) * ‖∫ p, Complex.exp ((t + w * Complex.I) * S p) ∂m‖ with hK
  have K0 : 0 ≤ K := mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
  calc _ = ∫⁻ p, ∫⁻ x in Set.Ici y, gaussianPDF (-s ^ 2 / 2) (s ^ 2).toNNReal (x - S p) ∂volume ∂m := by
        rw [lintegral_prod _ (Measurable.lintegral_prod_right' (f := fun q : ((Fin n → ℝ) × (Fin h → ℝ)) × ℝ => gaussianPDF (-s ^ 2 / 2) (s ^ 2).toNNReal (q.2 - S q.1))
          (hp.comp (by fun_prop))).aemeasurable]
        exact lintegral_congr fun x => lintegral_congr fun θ => (sub_sub y _ _ ▸ point (x, θ) :)
    _ ≤ ∫⁻ x in Set.Ici y, .ofReal (K * exp (-t * x)) := by
        rw [lintegral_lintegral_swap (f := fun p x => gaussianPDF (-s ^ 2 / 2) (s ^ 2).toNNReal (x - S p)) (hp.comp (by fun_prop)).aemeasurable]
        exact lintegral_mono fun x => (density_le s0 hS iS x).trans_eq (by rw [mul_comm])
    _ = .ofReal (K * (exp (-t * y) / t)) := by
        have i := (integrableOn_Ici_iff_integrableOn_Ioi).2 (integrableOn_exp_mul_Ioi (a := -t) (by linarith) y)
        rw [← ofReal_integral_eq_lintegral_ofReal (i.const_mul _) (.of_forall fun _ => by positivity), integral_const_mul, integral_Ici_eq_integral_Ioi,
          integral_exp_mul_Ioi (by linarith), neg_div_neg_eq]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have I : ∫ w in Set.Ioi (0 : ℝ), exp (-(s * w) ^ 2 / 2) * ‖∫ p, Complex.exp ((t + w * Complex.I) * S p) ∂m‖ ≤ exp (h * logMgf L t) * onLine L h n μ t := by
          rw [onLine, ← integral_const_mul]
          refine integral_mono_of_nonneg (.of_forall fun _ => by positivity) (Integrable.integrableOn (Integrable.const_mul ?_ _)) (.of_forall fun w => ?_)
          · have mt : Measurable fun w : ℝ => ∫ y : ℝ, Complex.exp ((t + w * Complex.I) * y) ∂μ :=
              (StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ => Complex.exp ((t + p.1 * Complex.I) * p.2)) (ν := μ) (Continuous.stronglyMeasurable (by fun_prop))).measurable
            refine ((integrable_exp_neg_mul_sq (b := s ^ 2 / 2) (by positivity)).mul_const ((∫ y, exp (t * y) ∂μ) ^ n)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
              (.of_forall fun w => ?_)
            rw [Real.norm_of_nonneg (by positivity), show -(s * w) ^ 2 / 2 = -(s ^ 2 / 2) * w ^ 2 by ring]
            refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (by positivity) (pow_le_one₀ (exp_pos _).le (exp_le_one_iff.2 (neg_nonpos.2 (by positivity))))).trans ?_) (exp_pos _).le
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_transform ..) n
          · have e : ‖∫ p, Complex.exp ((t + w * Complex.I) * S p) ∂m‖ =
                ‖∫ y : ℝ, Complex.exp ((t + w * Complex.I) * y) ∂μ‖ ^ n * ‖∫ y : ℝ, Complex.exp ((t + w * Complex.I) * y) ∂free L‖ ^ h := by
              simp only [S, m, Complex.ofReal_add, mul_add (t + w * Complex.I : ℂ), Complex.exp_add, Complex.ofReal_sum, mul_sum, Complex.exp_sum]
              rw [integral_prod_mul (fun x : Fin n → ℝ => ∏ i, Complex.exp ((t + w * Complex.I) * x i)) (fun x : Fin h → ℝ => ∏ i, Complex.exp ((t + w * Complex.I) * x i)),
                integral_fintype_prod_eq_pow (fun y : ℝ => Complex.exp ((t + w * Complex.I) * y)), integral_fintype_prod_eq_pow (fun y : ℝ => Complex.exp ((t + w * Complex.I) * y)),
                Fintype.card_fin, Fintype.card_fin, norm_mul, norm_pow, norm_pow]
            have b := pow_le_pow_left₀ (norm_nonneg _) (bound w) h
            rw [sub_eq_add_neg, exp_add, mul_pow, ← exp_nat_mul] at b
            simp only [e]
            exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) (exp_pos _).le).trans_eq (by ring)
        rw [hK, spread, sq_sqrt s2.le, show h * (logMgf L t + Prem.s2 * (t ^ 2 - t) / 2) - t * y = h * Prem.s2 * (t ^ 2 - t) / 2 + h * logMgf L t + -t * y by ring, exp_add, exp_add]
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left I (by positivity)) (by positivity)).trans_eq ?_
        field_simp

end Glaze.Game.Joined.Qty
