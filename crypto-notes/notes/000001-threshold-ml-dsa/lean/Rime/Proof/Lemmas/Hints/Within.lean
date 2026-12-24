import Rime.Proof.Lemmas.Hints.Defs

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Rime.Lemmas.Hints

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]

lemma bind_le_smul {a c : ℝ≥0∞} {μ ν : Measure A} {f g : A → Measure B} (hf : Measurable f)
    (hg : Measurable g) (h : μ ≤ a • ν) (hk : ∀ᵐ x ∂μ, f x ≤ c • g x) :
    μ.bind f ≤ (a * c) • ν.bind g := by
  rw [Measure.le_iff]
  intro s hs
  have hm : Measurable fun x => g x s := (Measure.measurable_coe hs).comp hg
  rw [Measure.smul_apply, Measure.bind_apply hs hf.aemeasurable,
    Measure.bind_apply hs hg.aemeasurable]
  calc ∫⁻ x, f x s ∂μ ≤ ∫⁻ x, c * g x s ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hk] with x hx
        simpa using hx s
    _ ≤ ∫⁻ x, c * g x s ∂(a • ν) := lintegral_mono' h le_rfl
    _ = (a * c) • ∫⁻ x, g x s ∂ν := by
        rw [lintegral_smul_measure, lintegral_const_mul _ hm, smul_eq_mul, smul_eq_mul, mul_assoc]

end Rime.Lemmas.Hints
