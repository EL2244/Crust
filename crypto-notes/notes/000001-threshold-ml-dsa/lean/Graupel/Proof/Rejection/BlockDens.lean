import Graupel.Proof.Rejection.BlockDensBase
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal

namespace Mldsa.LawG

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma prod_shown (S : Finset ι) (φ : ℝ) (m y : ι → ℝ) :
    ∏ i ∈ S, k1 φ (m i) (y i) = ∏ i, (fun t => if i ∈ S then k1 φ (m i) t else 1) (y i) := by
  simp [prod_ite_mem]

lemma measurable_mask (S : Finset ι) : Measurable (Graupel.Rejection.Abstract.restrict S) :=
  measurable_pi_iff.2 fun a => by
    unfold Graupel.Rejection.Abstract.restrict; split_ifs; exacts [measurable_pi_apply a, measurable_const]

lemma map_mask {φ : ℝ} (hφ : 0 < φ) (S : Finset ι) (m : ι → ℝ) :
    (gaussian ι).map (fun g => Graupel.Rejection.Abstract.restrict S (m + √φ • g)) =
             ((gaussian ι).withDensity fun y => ENNReal.ofReal (∏ i ∈ S, k1 φ (m i) (y i))).map (Graupel.Rejection.Abstract.restrict S) := by
  let μ : ι → Measure ℝ := fun i => if i ∈ S then gaussian₁.map (fun g => m i + √φ * g) else gaussian₁
  have hμ : ∀ i, IsProbabilityMeasure (μ i) := fun i => by
    simp only [μ]; split_ifs
    · exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    · infer_instance
  let ψ : ι → ℝ → ℝ := fun i t => if i ∈ S then k1 φ (m i) t else 1
  have hψi : ∀ i, Integrable (ψ i) gaussian₁ := fun i => by
    simp only [ψ]; split_ifs; exacts [integrable_k1 hφ _, integrable_const _]
  have hψ0 : ∀ i t, 0 ≤ ψ i t := fun i t => by
    simp only [ψ]; split_ifs; exacts [(k1_pos hφ _ _).le, zero_le_one]
  have hμψ : ∀ i, μ i = gaussian₁.withDensity fun t => ENNReal.ofReal (ψ i t) := fun i => by
    simp only [μ, ψ]; split_ifs
    · exact map_gauss1 hφ _
    · simp
  have h2 : Measure.pi μ =
      (gaussian ι).withDensity fun y => ENNReal.ofReal (∏ i ∈ S, k1 φ (m i) (y i)) := by
    refine Measure.pi_eq fun s hs => ?_
    have hi : ∀ a, Integrable ((s a).indicator (ψ a)) gaussian₁ := fun a => (hψi a).indicator (hs a)
    have h0 : ∀ a z, 0 ≤ (s a).indicator (ψ a) z := fun a z =>
      Set.indicator_nonneg (fun z _ => hψ0 a z) z
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
      ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have e : (Set.univ.pi s).indicator (fun z => ENNReal.ofReal (∏ i ∈ S, k1 φ (m i) (z i))) =
        fun z => ENNReal.ofReal (∏ a, (s a).indicator (ψ a) (z a)) := by
      funext z
      by_cases hz : z ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hz, prod_shown]; congr 1
        exact prod_congr rfl fun a _ => (Set.indicator_of_mem (hz a trivial) (ψ a)).symm
      · rw [Set.indicator_of_notMem hz]
        obtain ⟨a, ha⟩ : ∃ a, z a ∉ s a := by simpa using hz
        rw [prod_eq_zero (mem_univ a) (Set.indicator_of_notMem ha _)]; simp
    rw [e, gaussian, ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi)
      (Filter.Eventually.of_forall fun z => prod_nonneg fun a _ => h0 a _),
      integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg fun a _ => integral_nonneg (h0 a)]
    refine prod_congr rfl fun a _ => ?_
    rw [hμψ, withDensity_apply _ (hs a), ← lintegral_indicator (hs a),
      ofReal_integral_eq_lintegral_ofReal (hi a) (Filter.Eventually.of_forall (h0 a))]
    congr 1; funext z
    by_cases hz : z ∈ s a <;> simp [hz]
  let f : ι → ℝ → ℝ := fun i t => if i ∈ S then t else 0
  have hf : ∀ i, Measurable (f i) := fun i => by
    simp only [f]; split_ifs; exacts [measurable_id, measurable_const]
  have l : (gaussian ι).map (fun g => Graupel.Rejection.Abstract.restrict S (m + √φ • g)) =
      Measure.pi fun i => gaussian₁.map fun g => f i (m i + √φ * g) := by
    have hg : ∀ i, AEMeasurable (fun g : ℝ => f i (m i + √φ * g)) gaussian₁ := fun i =>
      ((hf i).comp (show Measurable fun g : ℝ => m i + √φ * g by fun_prop)).aemeasurable
    rw [gaussian, ← Measure.pi_map_pi hg]; rfl
  have r : (Measure.pi μ).map (Graupel.Rejection.Abstract.restrict S) = Measure.pi fun i => (μ i).map (f i) := by
    rw [← Measure.pi_map_pi (fun a => (hf a).aemeasurable)]; rfl
  rw [l, ← h2, r]
  congr 1; funext i
  by_cases hi : i ∈ S
  · simp only [μ, if_pos hi]
    rw [Measure.map_map (hf i) (by fun_prop)]; rfl
  · simp only [μ, f, if_neg hi]

end Mldsa.LawG
