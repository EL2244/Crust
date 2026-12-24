import Graupel.Proof.Rejection.Tilt
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal

namespace Mldsa.LawG

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def k1 (φ m z : ℝ) : ℝ := (√φ)⁻¹ * Real.exp (-(z - m) ^ 2 / (2 * φ) + z ^ 2 / 2)

lemma k1_pos {φ : ℝ} (hφ : 0 < φ) (m z : ℝ) : 0 < k1 φ m z := by unfold k1; positivity

lemma continuous_k1 (φ m : ℝ) : Continuous (k1 φ m) := by unfold k1; fun_prop

lemma measurable_k1 (φ m : ℝ) : Measurable (k1 φ m) := (continuous_k1 φ m).measurable

lemma k1_mul {φ : ℝ} (hφ : 0 < φ) (m z : ℝ) :
    (√(2 * Real.pi * 1))⁻¹ * Real.exp (-z ^ 2 / (2 * 1)) * k1 φ m z =
      (√(2 * Real.pi * φ))⁻¹ * Real.exp (-(z - m) ^ 2 / (2 * φ)) := by
  have e3 : √(2 * Real.pi * φ) = √(2 * Real.pi * 1) * √φ := by
    rw [← Real.sqrt_mul (by have := Real.pi_pos; positivity), mul_one]
  have e4 : Real.exp (-z ^ 2 / (2 * 1)) * Real.exp (z ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]; simp [neg_div]
  rw [k1, e3, mul_inv, Real.exp_add]
  linear_combination ((√(2 * Real.pi * 1))⁻¹ * (√φ)⁻¹ * Real.exp (-(z - m) ^ 2 / (2 * φ))) * e4

lemma Nd_div {φ : ℝ} (hφ : 0 < φ) (m z : ι → ℝ) :
    Nd φ (z - m) / Nd 1 z = ∏ a, k1 φ (m a) (z a) := by
  rw [div_eq_iff (Nd_pos one_pos z).ne', Nd, Nd, ← prod_mul_distrib]
  exact prod_congr rfl fun a _ => by rw [mul_comm (k1 _ _ _), k1_mul hφ]; rfl

lemma map_gauss1 {φ : ℝ} (hφ : 0 < φ) (m : ℝ) :
    gaussian₁.map (fun g => m + √φ * g) = gaussian₁.withDensity fun z => ENNReal.ofReal (k1 φ m z) := by
  have h1 : gaussian₁.map (fun g => m + √φ * g) = gaussianReal m ⟨φ, hφ.le⟩ := by
    have : (fun g => m + √φ * g) = (fun x => m + x) ∘ fun g => √φ * g := rfl
    rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt hφ.le]; rfl
  have hne : (⟨φ, hφ.le⟩ : ℝ≥0) ≠ 0 := fun h => hφ.ne' (congrArg NNReal.toReal h)
  rw [h1, gaussianReal_of_var_ne_zero _ hne, gaussian₁, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (measurable_k1 φ m).ennreal_ofReal]
  congr 1; funext z
  simp only [gaussianPDF, Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  have := k1_mul hφ m z
  simp only [gaussianPDFReal, NNReal.coe_mk, NNReal.coe_one, sub_zero]
  exact this.symm

lemma lintegral_k1 {φ : ℝ} (hφ : 0 < φ) (m : ℝ) : ∫⁻ z, ENNReal.ofReal (k1 φ m z) ∂gaussian₁ = 1 := by
  have h := congrArg (fun μ : Measure ℝ => μ Set.univ) (map_gauss1 hφ m)
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [← h, Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp

lemma integrable_k1 {φ : ℝ} (hφ : 0 < φ) (m : ℝ) : Integrable (k1 φ m) gaussian₁ :=
  ⟨(measurable_k1 φ m).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z => (k1_pos hφ m z).le),
      lintegral_k1 hφ]; exact ENNReal.one_lt_top⟩

lemma integral_k1 {φ : ℝ} (hφ : 0 < φ) (m : ℝ) : ∫ z, k1 φ m z ∂gaussian₁ = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z => (k1_pos hφ m z).le)
    (measurable_k1 φ m).aestronglyMeasurable, lintegral_k1 hφ]; rfl

lemma measurable_prod_k1 (φ : ℝ) (m : ι → ℝ) (s : Finset ι) :
    Measurable fun z : ι → ℝ => ∏ a ∈ s, k1 φ (m a) (z a) :=
  Finset.measurable_prod _ fun a _ => (measurable_k1 φ (m a)).comp (measurable_pi_apply a)

end Mldsa.LawG
