import JointTest.Statement.Mix
import Common.Tools.Mean

/-! # Mixtures over a real draw -/
noncomputable section
namespace JointTest.Proof
open MeasureTheory ProbabilityTheory Common
open scoped ENNReal
variable {X Y β γ : Type} [MeasurableSpace X] [MeasurableSpace Y] [Inhabited β] [Countable β]

theorem mix_apply (μ : Measure X) [IsProbabilityMeasure μ] {k : X → PMF β} (hk : ∀ b, Measurable fun x => k x b) (b : β) :
    mix μ k b = ∫⁻ x, k x b ∂μ := by
  have h : HasSum (fun b => ∫⁻ x, k x b ∂μ) 1 := by
    have e := lintegral_tsum (μ := μ) (f := fun b x => k x b) fun b => (hk b).aemeasurable
    simp only [PMF.tsum_coe, lintegral_const, measure_univ, mul_one] at e
    exact e ▸ ENNReal.summable.hasSum
  exact congrArg (fun p : PMF β => p b) (show mix μ k = ⟨_, h⟩ from dif_pos h)

theorem mixes : Mixes := fun _ _ _ _ _ μ _ _ hk b => mix_apply μ hk b

omit [Inhabited β] in
theorem measurable_mean {k : X → PMF β} (hk : ∀ b, Measurable fun x => k x b) {φ : X → β → ℝ≥0∞}
    (hφ : ∀ b, Measurable fun x => φ x b) : Measurable fun x => mean (k x) (φ x) :=
  Measurable.ennreal_tsum fun b => (hk b).mul (hφ b)

theorem mean_mix (μ : Measure X) [IsProbabilityMeasure μ] {k : X → PMF β} (hk : ∀ b, Measurable fun x => k x b)
    (φ : β → ℝ≥0∞) : mean (mix μ k) φ = ∫⁻ x, mean (k x) φ ∂μ := by
  unfold mean
  rw [lintegral_tsum fun b => ((hk b).mul_const _).aemeasurable]
  exact tsum_congr fun b => by rw [mix_apply μ hk, lintegral_mul_const _ (hk b)]

omit [Inhabited β] [Countable β] in
theorem measurable_pure [MeasurableSpace β] [MeasurableSingletonClass β] {f : X → β} (hf : Measurable f) (b : β) :
    Measurable fun x => (pure (f x) : PMF β) b := by
  classical
  have : (fun x => (pure (f x) : PMF β) b) = (f ⁻¹' {b}).indicator 1 := funext fun x => by
    show PMF.pure (f x) b = _
    rw [PMF.pure_apply, Set.indicator_apply]
    simp [eq_comm]
  rw [this]
  exact measurable_one.indicator (hf (measurableSet_singleton b))

omit [Inhabited β] in
theorem measurable_bind {k : X → PMF β} {l : X → β → PMF γ} (hk : ∀ b, Measurable fun x => k x b)
    (hl : ∀ b c, Measurable fun x => l x b c) (c : γ) : Measurable fun x => (k x).bind (l x) c :=
  Measurable.ennreal_tsum fun b => (hk b).mul (hl b c)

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
