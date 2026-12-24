import Ml87.Glaze.JointTest.Statement.Held
import Ml87.Glaze.JointTest.Proof.NonceMix
-- A copy of `JointTest.Proof.Looks`, cut to what is used here, with no constant changed.
/-! # A held secret acts as one draw: proof -/
noncomputable section
namespace JointTest.Proof
open MeasureTheory Common
open scoped ENNReal
variable {X Y Z β γ : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [Inhabited β] [Countable β]
  (μ : Measure X) [IsProbabilityMeasure μ] {k : X → PMF β} (hk : ∀ b, Measurable fun x => k x b)
include hk

theorem posterior_prob {b : β} (hb : mix μ k b ≠ 0) : IsProbabilityMeasure (posterior μ k b) := ⟨by
  rw [posterior, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← mix_apply μ hk, smul_eq_mul,
    ENNReal.inv_mul_cancel hb (PMF.apply_ne_top _ _)]⟩
/-- Bayes' rule: the mass of a value times a mean under its posterior. -/
theorem mul_lintegral_posterior (b : β) {φ : X → ℝ≥0∞} (hφ : Measurable φ) :
    mix μ k b * ∫⁻ x, φ x ∂posterior μ k b = ∫⁻ x, k x b * φ x ∂μ := by
  by_cases hb : mix μ k b = 0
  · rw [hb, zero_mul]
    rw [mix_apply μ hk, lintegral_eq_zero_iff (hk b)] at hb
    exact (lintegral_eq_zero_of_ae_eq_zero (hb.mono fun x hx => by simp only [hx, Pi.zero_apply, zero_mul])).symm
  · rw [posterior, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hb (PMF.apply_ne_top _ _), one_mul,
      lintegral_withDensity_eq_lintegral_mul _ (hk b) hφ]
    rfl
theorem look_prob : ∀ r ∈ (look μ k).support, IsProbabilityMeasure r.2 := fun r hr => by
  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact posterior_prob μ hk hb
omit hk [Countable β] [IsProbabilityMeasure μ] in
theorem mean_look (φ : β × Measure X → ℝ≥0∞) : mean (look μ k) φ = ∑' b, mix μ k b * φ (b, posterior μ k b) := mean_map ..
/-- A mean over the shown value of an integral under the posterior is one integral. -/
theorem mean_look_lintegral {φ : β → X → ℝ≥0∞} (hφ : ∀ b, Measurable (φ b)) :
    mean (look μ k) (fun r => ∫⁻ x, φ r.1 x ∂r.2) = ∫⁻ x, mean (k x) (φ · x) ∂μ := by
  rw [mean_look]
  simp only [fun b => mul_lintegral_posterior μ hk b (hφ b)]
  exact (lintegral_tsum fun b => ((hk b).mul (hφ b)).aemeasurable).symm

omit hk in
theorem looks : Looks := by
  intro X Y Z β γ _ _ _ _ _ _ _ μ ν _ _ k f k' hk hf hk'
  refine ⟨look_prob μ hk, fun b c => ?_⟩
  classical
  rw [← mean_ind_eq, mean_bind, mean_look, tsum_eq_single b fun b' hb' => mul_eq_zero_of_right _ (by
    rw [mean_map]; exact (mean_ind_eq_zero ..).2 fun _ _ e => hb' (Prod.ext_iff.1 e).1)]
  have m : Measurable fun p : X × Y => k' b (f p) c := (hk' b c).comp hf
  have inner (x : X) : ∫⁻ y, k x b * k' b (f (x, y)) c ∂ν = k x b * ∫⁻ y, k' b (f (x, y)) c ∂ν :=
    lintegral_const_mul _ (m.comp measurable_prodMk_left)
  rw [lintegral_prod (fun p : X × Y => k p.1 b * k' b (f p) c) (((hk b).comp measurable_fst).mul m).aemeasurable]
  simp only [inner]
  rw [← mul_lintegral_posterior μ hk b m.lintegral_prod_right']
  by_cases hb : mix μ k b = 0
  · rw [hb, zero_mul, zero_mul]
  haveI := posterior_prob μ hk hb
  haveI := (Measure.isProbabilityMeasure_map_iff (μ := (posterior μ k b).prod ν) hf.aemeasurable).2 inferInstance
  congr 1
  rw [mean_map, mean_congr _ fun c' _ => ind_congr (p' := c' = c) (by simp), mean_ind_eq, mix_apply _ (hk' b),
    lintegral_map (hk' b c) hf, lintegral_prod _ m.aemeasurable]
end JointTest.Proof
