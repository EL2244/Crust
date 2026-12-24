import Glaze.Game.Proof.Figures.Plan
/-! # The mean of the lack, by the transform on a vertical line

Tilt by `e^{t x}`. The normal density is a Fourier integral, so after any further draw the tilted density is at most the integral of
the size of the transform, divided by `2π`. The factor `e^{-t x}` then has the integral `1/t` on a half line. -/
noncomputable section
namespace Glaze.Game.Qty
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

/-- The density of the honest scores as a Fourier integral on the line with real part `t`. -/
theorem pdf_fourier {s : ℝ} (hs : 0 < s) (t u : ℝ) :
    (gaussianPDFReal (-s ^ 2 / 2) (s ^ 2).toNNReal u : ℂ) = (exp (s ^ 2 * (t ^ 2 - t) / 2 - t * u) / (2 * π) : ℝ) *
      ∫ w : ℝ, Complex.exp (Complex.I * (t * s ^ 2 - s ^ 2 / 2 - u : ℝ) * w) * Complex.exp (-(s ^ 2 / 2 : ℝ) * (w : ℂ) ^ 2) := by
  have h2 : 0 < s ^ 2 := by positivity
  rw [fourierIntegral_gaussian (by rw [Complex.ofReal_re]; positivity)]
  have e1 : ((π : ℂ) / (s ^ 2 / 2 : ℝ)) ^ (1 / 2 : ℂ) = (√(2 * π) / s : ℝ) := by
    rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow (by positivity),
      ← sqrt_eq_rpow, show π / (s ^ 2 / 2) = 2 * π / s ^ 2 by field_simp, sqrt_div' _ h2.le, sqrt_sq hs.le]
  have e2 : Complex.exp (-((t * s ^ 2 - s ^ 2 / 2 - u : ℝ) : ℂ) ^ 2 / (4 * (s ^ 2 / 2 : ℝ))) =
      (exp (-(t * s ^ 2 - s ^ 2 / 2 - u) ^ 2 / (4 * (s ^ 2 / 2))) : ℝ) := by push_cast; rfl
  rw [e1, e2, ← Complex.ofReal_mul, ← Complex.ofReal_mul, gaussianPDFReal, Real.coe_toNNReal _ h2.le, sqrt_mul' _ h2.le, sqrt_sq hs.le]
  congr 1
  have r : 0 < √(2 * π) := by positivity
  have q : √(2 * π) * √(2 * π) = 2 * π := mul_self_sqrt (by positivity)
  have e3 : exp (-(u - -s ^ 2 / 2) ^ 2 / (2 * s ^ 2)) =
      exp (s ^ 2 * (t ^ 2 - t) / 2 - t * u) * exp (-(t * s ^ 2 - s ^ 2 / 2 - u) ^ 2 / (4 * (s ^ 2 / 2))) := by
    rw [← exp_add]; congr 1; field_simp; ring
  generalize √(2 * π) = z at r q
  rw [e3, ← q]
  field_simp

variable {Ω : Type} [MeasurableSpace Ω] {m : Measure Ω} [SFinite m] {S : Ω → ℝ}

/-- The density after a further draw `S`. -/
theorem density_le {s t : ℝ} (hs : 0 < s) (hS : Measurable S) (hi : Integrable (fun y => exp (t * S y)) m) (x : ℝ) :
    ∫⁻ y, gaussianPDF (-s ^ 2 / 2) (s ^ 2).toNNReal (x - S y) ∂m ≤ .ofReal (exp (-t * x) * (exp (s ^ 2 * (t ^ 2 - t) / 2) / π *
      ∫ w in Ioi (0 : ℝ), exp (-(s * w) ^ 2 / 2) * ‖∫ y, Complex.exp ((t + w * Complex.I) * S y) ∂m‖)) := by
  set c : ℝ := exp (s ^ 2 * (t ^ 2 - t) / 2 - t * x) / (2 * π) with hc
  set φ : ℝ → ℂ := fun w => Complex.exp (Complex.I * (t * s ^ 2 - s ^ 2 / 2 - x : ℝ) * w) * Complex.exp (-(s ^ 2 / 2 : ℝ) * (w : ℂ) ^ 2)
  set T : ℝ → ℂ := fun w => ∫ y, Complex.exp ((t + w * Complex.I) * S y) ∂m
  have nφ (w : ℝ) : ‖φ w‖ = exp (-(s * w) ^ 2 / 2) := by
    simp only [φ, norm_mul, Complex.norm_exp]
    rw [← exp_add]; congr 1
    simp [← Complex.ofReal_pow]; ring
  have nE (w : ℝ) (y) : ‖Complex.exp ((t + w * Complex.I) * S y)‖ = exp (t * S y) := by
    rw [Complex.norm_exp]; simp
  have ig : Integrable fun w : ℝ => exp (-(s * w) ^ 2 / 2) :=
    (integrable_exp_neg_mul_sq (b := s ^ 2 / 2) (by positivity)).congr (.of_forall fun w => by simp only; congr 1; ring)
  have point (y) : (gaussianPDFReal (-s ^ 2 / 2) (s ^ 2).toNNReal (x - S y) : ℂ) =
      c * ∫ w : ℝ, Complex.exp ((t + w * Complex.I) * S y) * φ w := by
    rw [pdf_fourier hs t, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [hc, φ]
    push_cast
    simp only [div_mul_eq_mul_div, ← Complex.exp_add]
    congr 2; ring
  have joint : Integrable (Function.uncurry fun (y : Ω) (w : ℝ) => Complex.exp ((t + w * Complex.I) * S y) * φ w) (m.prod volume) := by
    refine (hi.mul_prod ig).mono' (Measurable.aestronglyMeasurable ?_) (.of_forall fun p => le_of_eq ?_)
    · simp only [φ, Function.uncurry_def]; fun_prop
    · simp only [Function.uncurry_def, norm_mul, nφ, nE]
  have ip : Integrable (fun y => gaussianPDFReal (-s ^ 2 / 2) (s ^ 2).toNNReal (x - S y)) m := by
    have := (joint.integral_prod_left.const_mul (c : ℂ)).norm
    refine this.congr (.of_forall fun y => ?_)
    simp only [Function.uncurry_def]
    rw [← point, Complex.norm_of_nonneg (gaussianPDFReal_nonneg ..)]
  have even (w : ℝ) : ‖T (-w)‖ = ‖T w‖ := by
    rw [← Complex.norm_conj, ← integral_conj]
    refine congrArg _ (integral_congr_ae (.of_forall fun y => ?_))
    simp only [← Complex.exp_conj]; simp
  have half : ∫ w : ℝ, exp (-(s * w) ^ 2 / 2) * ‖T w‖ = 2 * ∫ w in Ioi (0 : ℝ), exp (-(s * w) ^ 2 / 2) * ‖T w‖ := by
    rw [← integral_comp_abs (f := fun w => exp (-(s * w) ^ 2 / 2) * ‖T w‖)]
    refine integral_congr_ae (.of_forall fun w => ?_)
    rcases abs_choice w with h | h <;> simp only [h, even, mul_neg, neg_sq]
  simp only [gaussianPDF]
  rw [← ofReal_integral_eq_lintegral_ofReal ip (.of_forall fun _ => gaussianPDFReal_nonneg ..)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ = ‖∫ y, (gaussianPDFReal (-s ^ 2 / 2) (s ^ 2).toNNReal (x - S y) : ℂ) ∂m‖ := by
        rw [integral_complex_ofReal, Complex.norm_of_nonneg (integral_nonneg fun _ => gaussianPDFReal_nonneg ..)]
    _ = c * ‖∫ w : ℝ, T w * φ w‖ := by
        simp only [point, integral_const_mul]
        rw [integral_integral_swap joint, norm_mul, Complex.norm_of_nonneg (by positivity)]
        simp only [integral_mul_const, T]
    _ ≤ c * ∫ w : ℝ, exp (-(s * w) ^ 2 / 2) * ‖T w‖ := by
        refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_) (by positivity)
        simp only [norm_mul, nφ, mul_comm]
    _ = _ := by
        rw [half, hc, sub_eq_add_neg, exp_add, neg_mul]
        field_simp
        rfl

/-- The transform of the terms `K < 0`. -/
theorem low_transform {t : ℝ} (ht : 1 < t) : ∫⁻ e, .ofReal (exp (t * e)) ∂tablePart 128 combTable (Iio 0) = .ofReal (lowTransform t) := by
  have inj : Function.Injective fun j : ℕ => -1 - (j : ℤ) := fun a b h => by simpa using h
  have r0 : (0 : ℝ) < 2 ^ (1 - t) := by positivity
  have r1 : (2 : ℝ) ^ (1 - t) < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set A : ℝ := (∑ J, exp (t * combTable J)) / 128 * (2 ^ (1 - t) / 2)
  have sum := (hasSum_geometric_of_lt_one r0.le r1).mul_left A
  rw [Glaze.Proof.lintegral_tablePart combTable _ (by fun_prop), ← inj.tsum_eq (fun K hK => by
      have : K ∈ Iio (0 : ℤ) := by by_contra h; exact hK (if_neg h)
      exact ⟨(-1 - K).toNat, by have := mem_Iio.1 this; simp only; omega⟩),
    show lowTransform t = A * (1 - 2 ^ (1 - t))⁻¹ by simp only [lowTransform, A]; field_simp, ← sum.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) sum.summable]
  refine tsum_congr fun j => ?_
  rw [if_pos (by simp only [mem_Iio]; omega), tsum_fintype]
  simp only [Glaze.Proof.wt, ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 ^ (-(-1 - (j : ℤ) + 1)) / (128 : ℕ) by positivity)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  congr 1
  simp only [A, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun J _ => ?_
  have e : (2 : ℝ) ^ (-(-1 - (j : ℤ) + 1)) * exp (t * (((-1 - (j : ℤ) : ℤ) : ℝ) * log 2)) = 2 ^ (1 - t) / 2 * (2 ^ (1 - t)) ^ j := by
    rw [← rpow_natCast, ← rpow_mul two_pos.le, ← rpow_sub_one two_ne_zero, ← rpow_intCast, ← rpow_add two_pos,
      rpow_def_of_pos two_pos, rpow_def_of_pos two_pos, ← exp_add]
    congr 1; push_cast; ring
  rw [mul_add, exp_add, mul_assoc, ← e]
  push_cast; ring

theorem lowTransform_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ lowTransform t := by
  have r1 : (2 : ℝ) ^ (1 - t) < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have : (0 : ℝ) < 1 - 2 ^ (1 - t) := by linarith
  unfold lowTransform; positivity

/-- The bound for any further draw `S`. -/
theorem lack_le_transform {s t : ℝ} (hs : 0 < s) (ht : 1 < t) (hS : Measurable S) (hi : Integrable (fun y => exp (t * S y)) m) (Λ a : ℝ) :
    ∫⁻ y, .ofReal (lackLow 128 combTable s Λ (S y + a)) ∂m ≤
      .ofReal (exp (s ^ 2 * (t ^ 2 - t) / 2 + t * (a - Λ)) * lowTransform t / t / π *
        ∫ w in Ioi (0 : ℝ), exp (-(s * w) ^ 2 / 2) * ‖∫ y, Complex.exp ((t + w * Complex.I) * S y) ∂m‖) := by
  set K : ℝ := exp (s ^ 2 * (t ^ 2 - t) / 2) / π *
    ∫ w in Ioi (0 : ℝ), exp (-(s * w) ^ 2 / 2) * ‖∫ y, Complex.exp ((t + w * Complex.I) * S y) ∂m‖ with hK
  have K0 : 0 ≤ K := mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
  have hp := measurable_gaussianPDF (-s ^ 2 / 2) (s ^ 2).toNNReal
  have L0 := lowTransform_nonneg ht
  have point (y) : ENNReal.ofReal (lackLow 128 combTable s Λ (S y + a)) = ∫⁻ x in Ici (Λ - a),
      ∫⁻ e, gaussianPDF (-s ^ 2 / 2) (s ^ 2).toNNReal (x - e - S y) ∂tablePart 128 combTable (Iio 0) := by
    rw [← Glaze.Proof.low_mass (by norm_num) combFigures'.2.1, Glaze.Proof.part_conv _ (by positivity) measurableSet_Ici,
      ← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici, ← lintegral_sub_right_eq_self _ (S y)]
    refine lintegral_congr fun x => ?_
    simp only [indicator_apply, mem_Ici, Glaze.Proof.partDensity, sub_right_comm x (S y)]
    exact if_congr (by constructor <;> intro h <;> linarith) rfl rfl
  simp only [point]
  rw [lintegral_lintegral_swap (Measurable.lintegral_prod_right' (f := fun p : (Ω × ℝ) × ℝ =>
    gaussianPDF (-s ^ 2 / 2) (s ^ 2).toNNReal (p.1.2 - p.2 - S p.1.1)) (hp.comp (by fun_prop))).aemeasurable]
  calc _ ≤ ∫⁻ x in Ici (Λ - a), .ofReal (K * lowTransform t * exp (-t * x)) := by
        refine lintegral_mono fun x => ?_
        rw [lintegral_lintegral_swap (f := fun y e => gaussianPDF (-s ^ 2 / 2) (s ^ 2).toNNReal (x - e - S y))
          (hp.comp (by fun_prop)).aemeasurable]
        refine (lintegral_mono fun e => density_le hs hS hi (x - e)).trans_eq ?_
        rw [← hK, mul_right_comm, ENNReal.ofReal_mul (by positivity), ← low_transform ht, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun e => ?_
        rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← exp_add, mul_comm]
        congr 3; ring
    _ = _ := by
        have i := (integrableOn_Ici_iff_integrableOn_Ioi).2 (integrableOn_exp_mul_Ioi (a := -t) (by linarith) (Λ - a))
        rw [← ofReal_integral_eq_lintegral_ofReal (i.const_mul _) (.of_forall fun _ => by positivity), integral_const_mul,
          integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (by linarith), hK, exp_add, show t * (a - Λ) = -t * (Λ - a) by ring]
        congr 1
        have : t ≠ 0 := by linarith
        generalize (∫ w in Ioi (0 : ℝ), _ : ℝ) = I
        field_simp

theorem integrable_exp_sum (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) {t : ℝ} (hi : Integrable (fun y => exp (t * y)) μ) :
    Integrable (fun y : Fin n → ℝ => exp (t * ∑ i, y i)) (Measure.pi fun _ => μ) := by
  simp only [Finset.mul_sum, exp_sum]
  exact Integrable.fintype_prod (f := fun _ y => exp (t * y)) fun _ => hi

theorem inversion : Inversion := by
  intro μ _ n s Λ a t hs ht hi
  refine (lack_le_transform hs ht (by fun_prop) (integrable_exp_sum μ n (hi t)) Λ a).trans_eq ?_
  congr 3
  funext w
  simp only [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  rw [integral_fintype_prod_eq_pow (fun y : ℝ => Complex.exp ((t + w * Complex.I) * y)), Fintype.card_fin, norm_pow]

end Glaze.Game.Qty
