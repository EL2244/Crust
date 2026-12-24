import Ml87.Glaze.JointTest.Proof.NonceMix
-- A copy of `JointTest.Proof.NonceMix`, cut to what is used here.
/-! # Mixtures over a real draw -/
noncomputable section
namespace JointTest.Proof
open MeasureTheory ProbabilityTheory Common
open scoped ENNReal
variable {X Y β γ : Type} [MeasurableSpace X] [MeasurableSpace Y] [Inhabited β] [Countable β]

/-- A mixture through a map of the real draw. -/
theorem mix_map (μ : Measure X) [IsProbabilityMeasure μ] {f : X → Y} (hf : Measurable f) {k : Y → PMF β}
    (hk : ∀ b, Measurable fun y => k y b) : mix μ (fun x => k (f x)) = mix (μ.map f) k := by
  haveI := (Measure.isProbabilityMeasure_map_iff (μ := μ) hf.aemeasurable).2 inferInstance
  ext b
  rw [mix_apply μ (fun b => (hk b).comp hf), mix_apply _ hk, lintegral_map (hk b) hf]

theorem mix_le {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ≥0∞} (h : μ ≤ c • ν)
    {k : X → PMF β} (hk : ∀ b, Measurable fun x => k x b) : RatioLe c (mix μ k) (mix ν k) := fun b => by
  rw [mix_apply μ hk, mix_apply ν hk]
  exact (lintegral_mono' h le_rfl).trans_eq (by rw [lintegral_smul_measure, smul_eq_mul])

end JointTest.Proof
