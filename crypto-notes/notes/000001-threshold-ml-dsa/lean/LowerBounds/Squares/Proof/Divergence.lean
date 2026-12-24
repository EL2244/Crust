import Mathlib

/-!
# Three facts on relative entropy

Sufficiency (a divergence between densities that read a statistic alone is the divergence of the statistic), the
chain rule against a product, and the variational lower bound by a test function.
-/

noncomputable section

namespace LowerBounds.Squares

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

lemma map_withDensity_comp (ρ : Measure X) {g : X → Y} (hg : Measurable g) {a : Y → ℝ≥0∞} (ha : Measurable a) :
    (ρ.withDensity (a ∘ g)).map g = (ρ.map g).withDensity a := by
  ext s hs
  rw [Measure.map_apply hg hs, withDensity_apply _ (hg hs), withDensity_apply _ hs,
    setLIntegral_map hs ha hg]
  rfl

lemma klDiv_withDensity_self (B : Measure X) [IsFiniteMeasure B] {r : X → ℝ≥0∞} (hr : Measurable r)
    [IsFiniteMeasure (B.withDensity r)] :
    klDiv (B.withDensity r) B = ∫⁻ x, ENNReal.ofReal (klFun (r x).toReal) ∂B := by
  rw [klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous _ _)]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity B hr] with x hx using by rw [hx]

/-- Sufficiency: two densities that read `g x` alone are as far apart as their images under `g`. -/
lemma klDiv_withDensity_comp (ρ : Measure X) [IsFiniteMeasure ρ] {g : X → Y} (hg : Measurable g)
    {a b : Y → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b)
    [IsFiniteMeasure (ρ.withDensity (a ∘ g))] [IsFiniteMeasure (ρ.withDensity (b ∘ g))] :
    klDiv (ρ.withDensity (a ∘ g)) (ρ.withDensity (b ∘ g)) =
      klDiv ((ρ.map g).withDensity a) ((ρ.map g).withDensity b) := by
  have hA := map_withDensity_comp ρ hg ha
  have hB := map_withDensity_comp ρ hg hb
  have : IsFiniteMeasure ((ρ.map g).withDensity a) := hA ▸ inferInstance
  have : IsFiniteMeasure ((ρ.map g).withDensity b) := hB ▸ inferInstance
  refine le_antisymm ?_ (by rw [← hA, ← hB]; exact klDiv_map_le _ _ hg)
  by_cases hac : (ρ.map g).withDensity a ≪ (ρ.map g).withDensity b
  swap
  · rw [klDiv_of_not_ac hac]; exact le_top
  set r := ((ρ.map g).withDensity a).rnDeriv ((ρ.map g).withDensity b) with hr
  have hrm : Measurable r := Measure.measurable_rnDeriv _ _
  have h1 : (ρ.map g).withDensity (b * r) = (ρ.map g).withDensity a := by
    rw [withDensity_mul _ hb hrm, Measure.withDensity_rnDeriv_eq _ _ hac]
  have h2 : b * r =ᵐ[ρ.map g] a :=
    (withDensity_eq_iff_of_sigmaFinite (hb.mul hrm).aemeasurable ha.aemeasurable).mp h1
  have h3 : ρ.withDensity (a ∘ g) = (ρ.withDensity (b ∘ g)).withDensity (r ∘ g) := by
    rw [← withDensity_mul _ (hb.comp hg) (hrm.comp hg)]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_of_ae_map hg.aemeasurable h2] with x hx
    exact hx.symm
  have : IsFiniteMeasure ((ρ.withDensity (b ∘ g)).withDensity (r ∘ g)) := h3 ▸ inferInstance
  rw [klDiv_eq_lintegral_klFun_of_ac hac, ← hr, h3, klDiv_withDensity_self _ (hrm.comp hg)]
  clear_value r
  rw [← hB, lintegral_map (by fun_prop) hg]
  exact le_of_eq rfl

/-- The chain rule against a product. -/
lemma klDiv_prod_chain [StandardBorelSpace Y] [Nonempty Y] (ν : Measure (X × Y)) [IsFiniteMeasure ν]
    (ρ : Measure X) [IsFiniteMeasure ρ] (η : Measure Y) [IsProbabilityMeasure η] :
    klDiv ν (ρ.prod η) = klDiv ν.fst ρ + klDiv ν (ν.fst.prod η) := by
  have h := klDiv_compProd_eq_add ν.fst ρ ν.condKernel (Kernel.const X η)
  rwa [Measure.disintegrate, Measure.compProd_const, Measure.compProd_const] at h

lemma fst_withDensity (ρ : Measure X) [SFinite ρ] (η : Measure Y) [SFinite η] {F : X × Y → ℝ≥0∞}
    (hF : Measurable F) :
    ((ρ.prod η).withDensity F).fst = ρ.withDensity fun x => ∫⁻ y, F (x, y) ∂η := by
  ext s hs
  rw [Measure.fst_apply hs, withDensity_apply _ (measurable_fst hs), withDensity_apply _ hs,
    ← Set.prod_univ, setLIntegral_prod _ hF.aemeasurable]
  simp

lemma mul_le_klFun (r ψ : ℝ) (hr : 0 ≤ r) : r * ψ + 1 ≤ klFun r + Real.exp ψ := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [klFun_zero, Real.exp_nonneg]
  · have h := Real.add_one_le_exp (ψ - Real.log r)
    rw [Real.exp_sub, Real.exp_log hr, le_div_iff₀ hr] at h
    rw [klFun_apply]
    nlinarith

/-- The variational lower bound: a test function `ψ` whose exponential has mass at most `C` under `ν`. -/
lemma test_le_klDiv (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ψ : X → ℝ}
    (hψm : Measurable ψ) (hψ : Integrable ψ μ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∫⁻ x, ENNReal.ofReal (Real.exp (ψ x)) ∂ν ≤ ENNReal.ofReal C) :
    ENNReal.ofReal (∫ x, ψ x ∂μ + ν.real Set.univ - C) ≤ klDiv μ ν := by
  by_cases htop : klDiv μ ν = ∞
  · rw [htop]; exact le_top
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp htop
  have hk : Integrable (fun x => klFun (μ.rnDeriv ν x).toReal) ν := (integrable_klFun_rnDeriv_iff hac).mpr hint
  have he : Integrable (fun x => Real.exp (ψ x)) ν := by
    refine (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun x => (Real.exp_pos _).le)).mp ?_
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hC
  have he' : ∫ x, Real.exp (ψ x) ∂ν ≤ C := by
    rw [← ofReal_integral_eq_lintegral_ofReal he (ae_of_all _ fun x => (Real.exp_pos _).le)] at hC
    exact (ENNReal.ofReal_le_ofReal_iff hC0).mp hC
  have hr : Integrable (fun x => (μ.rnDeriv ν x).toReal * ψ x) ν := by
    simpa using (integrable_rnDeriv_smul_iff hac).mpr hψ
  have hr' : ∫ x, (μ.rnDeriv ν x).toReal * ψ x ∂ν = ∫ x, ψ x ∂μ := by
    simpa using integral_rnDeriv_smul (f := ψ) hac
  rw [← ENNReal.ofReal_toReal htop, toReal_klDiv_eq_integral_klFun hac]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := integral_mono (hr.add (integrable_const (1 : ℝ))) (hk.add he)
    (fun x => mul_le_klFun _ (ψ x) ENNReal.toReal_nonneg)
  simp only [Pi.add_apply] at h
  rw [integral_add hr (integrable_const _), integral_add hk he, hr'] at h
  simp only [integral_const, smul_eq_mul, mul_one] at h
  linarith

end LowerBounds.Squares

end
