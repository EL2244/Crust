import LowerBounds.Reject.Masked.Proof.Normal
/-! # One axis: a Gaussian integral and a fixed point -/
noncomputable section
namespace LowerBounds.Reject.Masked.Tilt
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-- The mean of `exp(a y - c y² / 2)` for a standard normal `y`. -/
theorem mean_one (a : ℝ) {c : ℝ} (hc : 0 < 1 + c) :
    ∫⁻ y, ENNReal.ofReal (exp (a * y - c * y ^ 2 / 2)) ∂gaussianReal 0 1 =
      ENNReal.ofReal ((√(1 + c))⁻¹ * exp (a ^ 2 / (2 * (1 + c)))) := by
  set v : ℝ≥0 := ⟨(1 + c)⁻¹, (inv_pos.2 hc).le⟩ with hv
  have hv' : (v : ℝ) = (1 + c)⁻¹ := rfl
  have hv0 : v ≠ 0 := fun h => (inv_pos.2 hc).ne' (by rw [← hv', h]; rfl)
  have hm : Measurable fun y : ℝ => ENNReal.ofReal (exp (a * y - c * y ^ 2 / 2)) := by fun_prop
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hm]
  have e : ∀ y, (gaussianPDF 0 1 * fun y : ℝ => ENNReal.ofReal (exp (a * y - c * y ^ 2 / 2))) y =
      ENNReal.ofReal ((√(1 + c))⁻¹ * exp (a ^ 2 / (2 * (1 + c)))) * gaussianPDF (a / (1 + c)) v y := fun y => by
    rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1 : √(2 * π * (1 + c)⁻¹) = √(2 * π) * (√(1 + c))⁻¹ := by rw [sqrt_mul (by positivity), sqrt_inv]
    have h2 : 0 < √(1 + c) := sqrt_pos.2 hc
    have h3 : 0 < √(2 * π) := sqrt_pos.2 (by positivity)
    simp only [gaussianPDFReal, hv', NNReal.coe_one, mul_one, h1]
    have h4 : exp (-(y - 0) ^ 2 / 2) * exp (a * y - c * y ^ 2 / 2) =
        exp (a ^ 2 / (2 * (1 + c))) * exp (-(y - a / (1 + c)) ^ 2 / (2 * (1 + c)⁻¹)) := by
      rw [← exp_add, ← exp_add]; congr 1; field_simp; ring
    rw [mul_assoc, h4]; field_simp
  simp_rw [e]
  rw [lintegral_const_mul _ (measurable_gaussianPDF _ _), lintegral_gaussianPDF_eq_one _ hv0, mul_one]

/-- The mean of `exp(k y² / 2)` for a centred normal `y` of variance `t²`. -/
theorem mean_sq {k t : ℝ} (h : k * t ^ 2 < 1) :
    ∫⁻ y, ENNReal.ofReal (exp (k * y ^ 2 / 2)) ∂gaussianReal 0 (t ^ 2).toNNReal =
      ENNReal.ofReal ((√(1 - k * t ^ 2))⁻¹) := by
  have e : gaussianReal 0 (t ^ 2).toNNReal = (gaussianReal 0 1).map (t * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg t))
  rw [e, lintegral_map (by fun_prop) (by fun_prop)]
  have := mean_one 0 (c := -(k * t ^ 2)) (by linarith)
  simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, exp_zero, mul_one] at this
  rw [sub_eq_add_neg 1, ← this]
  refine lintegral_congr fun y => ?_
  congr 2; ring

/-- The numbers of a test function `exp(k ζ y - β y² / 2)` that two smoothings and the shifted density reproduce. -/
theorem fixed {r ι : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hι : 0 ≤ ι) : ∃ β k κ u w : ℝ,
    u = 1 + β * (1 - r) ∧ w = 1 + (β * r / u + ι) * (1 - r) ∧ 0 < u ∧ 0 < w ∧ (β * r / u + ι) * r / w = β ∧
    (k * r / u + 1) / w = k ∧ (1 - r) * (k ^ 2 * r) / u + (1 - r) * (k * r / u + 1) ^ 2 / w = κ ∧ κ * ι < 1 ∧
    1 ≤ u * w * (1 - κ * ι) * (1 + 2 * r / (1 - r) * ι) := by
  have hσ : 0 < 1 - r := sub_pos.2 hr1
  obtain ⟨P, hP1, hP⟩ : ∃ P : ℝ, 1 ≤ P ∧ (P - 1) * (P - r ^ 2) = (1 - r) * (1 + r) * ι * P := by
    set m := (1 - r) * (1 + r) * ι with hm
    have hm0 : 0 ≤ m := by positivity
    have hc : ContinuousOn (fun P : ℝ => (P - 1) * (P - r ^ 2) - m * P) (Set.Icc 1 (2 + m)) := by fun_prop
    have h0 : (0 : ℝ) ∈ Set.Icc ((1 - 1) * (1 - r ^ 2) - m * 1) ((2 + m - 1) * (2 + m - r ^ 2) - m * (2 + m)) := by
      constructor
      · linarith
      · have : r ^ 2 ≤ 1 := by nlinarith
        nlinarith
    obtain ⟨P, hP, e⟩ := intermediate_value_Icc (by linarith) hc h0
    exact ⟨P, hP.1, by simp only at e; linarith⟩
  have hP0 : 0 < P := by linarith
  have hPr : 0 < P - r := by linarith
  have hPr' : 0 < P + r := by linarith
  have hr' : 0 < 1 + r := by linarith
  have hι' : ι = (P - 1) * (P - r ^ 2) / ((1 - r) * (1 + r) * P) := by rw [hP]; field_simp
  have hκ : 1 - (1 - r) * P * (1 + r) / (P - r) ^ 2 * ι = P * (1 - r) ^ 2 / (P - r) ^ 2 := by
    rw [hι']; field_simp; ring
  refine ⟨r * (P - 1) / ((P + r) * (1 - r)), (1 + r) * P / ((P - r) * (P + r)), (1 - r) * P * (1 + r) / (P - r) ^ 2,
    P * (1 + r) / (P + r), (P + r) / (1 + r), ?_, ?_, by positivity, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp; ring
  · rw [hι']; field_simp; ring
  · rw [hι']; field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · have : 0 < P * (1 - r) ^ 2 / (P - r) ^ 2 := by positivity
    linarith
  · rw [hκ, hι']
    have key : (1 + r) * (P * (2 - r) - r) ≤ 2 * P * (P - r ^ 2) := by
      have h1 : 0 ≤ P - 1 := by linarith
      have h2 : r ^ 2 ≤ r := by nlinarith
      nlinarith [mul_nonneg h1 h1, mul_nonneg h1 hσ.le, mul_nonneg h1 (sub_nonneg.2 h2)]
    have e : P * (1 + r) / (P + r) * ((P + r) / (1 + r)) * (P * (1 - r) ^ 2 / (P - r) ^ 2) *
        (1 + 2 * r / (1 - r) * ((P - 1) * (P - r ^ 2) / ((1 - r) * (1 + r) * P))) =
        1 + r * (P - 1) * (2 * P * (P - r ^ 2) - (1 + r) * (P * (2 - r) - r)) / ((1 + r) * (P - r) ^ 2) := by
      field_simp; ring
    rw [e]
    have : 0 ≤ r * (P - 1) * (2 * P * (P - r ^ 2) - (1 + r) * (P * (2 - r) - r)) / ((1 + r) * (P - r) ^ 2) :=
      div_nonneg (mul_nonneg (mul_nonneg hr (by linarith)) (sub_nonneg.2 key)) (by positivity)
    linarith

end LowerBounds.Reject.Masked.Tilt
