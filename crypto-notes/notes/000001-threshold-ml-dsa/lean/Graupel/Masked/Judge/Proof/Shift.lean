import Graupel.Masked.Judge.Proof.Tail
import Mathlib.MeasureTheory.Group.Convolution
/-! # Tilted normal laws and the lemma of Neyman and Pearson for a normal log-likelihood ratio -/
noncomputable section
namespace Graupel.Masked.Judge
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

theorem pdf_tilt (b : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal (b * v) v x = gaussianPDFReal 0 v x * exp (b * x - b ^ 2 * v / 2) := by
  have : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  simp only [gaussianPDFReal, mul_assoc, ← exp_add]
  congr 2
  field_simp
  ring

theorem lintegral_tilt (b : ℝ) (v : ℝ≥0) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂gaussianReal (b * v) v = ∫⁻ x, ENNReal.ofReal (exp (b * x - b ^ 2 * v / 2)) * f x ∂gaussianReal 0 v := by
  by_cases hv : v = 0
  · subst hv; simp
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, gaussianPDF, pdf_tilt b hv, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), mul_assoc]

theorem integral_tilt (b : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (f : ℝ → ℝ) :
    ∫ x, f x ∂gaussianReal (b * v) v = ∫ x, exp (b * x - b ^ 2 * v / 2) * f x ∂gaussianReal 0 v := by
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  simp only [pdf_tilt b hv, smul_eq_mul, mul_assoc]

theorem lintegral_sum (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ h, ∫⁻ y, g (h + y) ∂gaussianReal m₂ v₂ ∂gaussianReal m₁ v₁ = ∫⁻ u, g u ∂gaussianReal (m₁ + m₂) (v₁ + v₂) := by
  rw [← gaussianReal_conv_gaussianReal, Measure.lintegral_conv hg]

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {s : ℝ}

theorem integrable_ratio (hX : Measurable X) (law : P.map X = normal 0 s) : Integrable (fun ω => exp (X ω - s ^ 2 / 2)) P := by
  have a : Integrable (fun x => exp (x - s ^ 2 / 2)) (P.map X) := by
    rw [law]
    refine ((integrable_exp_mul_gaussianReal (μ := 0) (v := NNReal.mk (s ^ 2) (sq_nonneg s)) 1).mul_const (exp (-(s ^ 2 / 2)))).congr
      (.of_forall fun x => ?_)
    simp only [one_mul, ← exp_add, sub_eq_add_neg]
  exact (integrable_map_measure (by fun_prop) hX.aemeasurable).1 a

theorem over_null (hX : Measurable X) (law : P.map X = normal 0 s) (hs : 0 < s) (t : ℝ) :
    ∫ ω, (Ioi (s * t)).indicator (fun _ => (1 : ℝ)) (X ω) ∂P = tail t := by
  rw [← integral_map hX.aemeasurable (measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable, law,
    integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one, normal_Ioi 0 hs]
  congr 1; field_simp; ring

theorem over_shift (hX : Measurable X) (law : P.map X = normal 0 s) (hs : 0 < s) (t : ℝ) :
    ∫ ω, exp (X ω - s ^ 2 / 2) * (Ioi (s * t)).indicator (fun _ => (1 : ℝ)) (X ω) ∂P = tail (t - s) := by
  have hv : NNReal.mk (s ^ 2) (sq_nonneg s) ≠ 0 := fun h => (pow_pos hs 2).ne' (congrArg NNReal.toReal h)
  have m : Measurable fun x => exp (x - s ^ 2 / 2) * (Ioi (s * t)).indicator (fun _ => (1 : ℝ)) x :=
    Measurable.mul (by fun_prop) (measurable_const.indicator measurableSet_Ioi)
  have e := integral_tilt 1 hv ((Ioi (s * t)).indicator fun _ => (1 : ℝ))
  simp only [one_mul, one_pow, NNReal.coe_mk] at e
  rw [← integral_map hX.aemeasurable m.aestronglyMeasurable, law, normal, ← e,
    integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one]
  change (normal (s ^ 2) s).real _ = _
  rw [normal_Ioi _ hs]
  congr 1; field_simp

/-- The lemma of Neyman and Pearson, where the likelihood ratio is `exp (X - s² / 2)` for a normal `X` of deviation `s`. -/
theorem neyman_pearson [IsProbabilityMeasure P] (hX : Measurable X) (law : P.map X = normal 0 s) (hs : 0 ≤ s) {φ : Ω → ℝ}
    (hφ : Measurable φ) (h0 : ∀ ω, 0 ≤ φ ω) (h1 : ∀ ω, φ ω ≤ 1) {t : ℝ} (h : ∫ ω, φ ω ∂P ≤ tail t) :
    ∫ ω, exp (X ω - s ^ 2 / 2) * φ ω ∂P ≤ tail (t - s) := by
  rcases hs.eq_or_lt with rfl | hs
  · have z : ∀ᵐ ω ∂P, X ω = 0 := by
      have : ∀ᵐ x ∂P.map X, x = 0 := by
        rw [law]; unfold normal
        have : NNReal.mk ((0 : ℝ) ^ 2) (sq_nonneg _) = 0 := by ext; simp
        rw [this, gaussianReal_zero_var]; simp
      exact (ae_map_iff hX.aemeasurable (measurableSet_singleton 0)).1 this
    rw [sub_zero]
    refine le_trans (le_of_eq (integral_congr_ae (z.mono fun ω e => ?_))) h
    simp [e]
  set l := exp (s * t - s ^ 2 / 2)
  set I : Ω → ℝ := fun ω => (Ioi (s * t)).indicator (fun _ => (1 : ℝ)) (X ω)
  have mI : Measurable I := (measurable_const.indicator measurableSet_Ioi).comp hX
  have bI : ∀ ω, ‖I ω‖ ≤ 1 := fun ω => by by_cases c : X ω ∈ Ioi (s * t) <;> simp [I, c]
  have bφ : ∀ ω, ‖φ ω‖ ≤ 1 := fun ω => by rw [Real.norm_of_nonneg (h0 ω)]; exact h1 ω
  have iE := integrable_ratio hX law
  have i1 := iE.mul_bdd hφ.aestronglyMeasurable (.of_forall bφ)
  have i2 := iE.mul_bdd mI.aestronglyMeasurable (.of_forall bI)
  have i3 : Integrable φ P := (integrable_const (1 : ℝ)).mono' hφ.aestronglyMeasurable (.of_forall bφ)
  have i4 : Integrable I P := (integrable_const (1 : ℝ)).mono' mI.aestronglyMeasurable (.of_forall bI)
  have key := integral_mono (i1.sub (i3.const_mul l)) (i2.sub (i4.const_mul l)) fun ω => by
    simp only [Pi.sub_apply]
    by_cases c : X ω ∈ Ioi (s * t)
    · have : l ≤ exp (X ω - s ^ 2 / 2) := exp_le_exp.2 (by linarith [mem_Ioi.1 c])
      simp only [I, indicator_of_mem c]
      nlinarith [h1 ω]
    · have : exp (X ω - s ^ 2 / 2) ≤ l := exp_le_exp.2 (by linarith [not_lt.1 (mt mem_Ioi.2 c)])
      simp only [I, indicator_of_notMem c]
      nlinarith [h0 ω]
  simp only [Pi.sub_apply] at key
  rw [integral_sub i1 (i3.const_mul l), integral_sub i2 (i4.const_mul l), integral_const_mul, integral_const_mul,
    over_null hX law hs, over_shift hX law hs] at key
  have : 0 < l := exp_pos _
  nlinarith

end
end Graupel.Masked.Judge
