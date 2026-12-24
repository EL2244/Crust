import Whiteout.Hints.Defs
/-! # Pointwise comparison of distributions -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace AdaptiveHints.Proof
variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
def Within (c : ℝ≥0∞) (μ ν : Measure A) : Prop := μ ≤ c • ν ∧ ν ≤ c • μ
lemma Within.refl (μ : Measure A) : Within 1 μ μ := by simp [Within]
lemma Within.of_eq {μ ν : Measure A} (h : μ = ν) : Within 1 μ ν := h ▸ Within.refl μ
lemma Within.symm {c : ℝ≥0∞} {μ ν : Measure A} (h : Within c μ ν) : Within c ν μ := ⟨h.2, h.1⟩

lemma smul_le_smul_measure {c : ℝ≥0∞} {μ ν : Measure A} (h : μ ≤ ν) : c • μ ≤ c • ν := by
  intro s; simp only [Measure.smul_apply, smul_eq_mul]; exact mul_le_mul_right (h s) c

lemma le_smul_trans {a b : ℝ≥0∞} {μ ν ξ : Measure A} (h₁ : μ ≤ a • ν) (h₂ : ν ≤ b • ξ) :
    μ ≤ (a * b) • ξ := by
  rw [mul_smul]; exact h₁.trans (smul_le_smul_measure h₂)

lemma Within.trans {a b : ℝ≥0∞} {μ ν ξ : Measure A} (h₁ : Within a μ ν) (h₂ : Within b ν ξ) :
    Within (a * b) μ ξ :=
  ⟨le_smul_trans h₁.1 h₂.1, by rw [mul_comm]; exact le_smul_trans h₂.2 h₁.2⟩

lemma le_smul_mono {a b : ℝ≥0∞} {μ ν : Measure A} (h : μ ≤ a • ν) (hab : a ≤ b) : μ ≤ b • ν := by
  refine h.trans fun s => ?_
  simp only [Measure.smul_apply, smul_eq_mul]; exact mul_le_mul_left hab _

lemma Within.mono {a b : ℝ≥0∞} {μ ν : Measure A} (h : Within a μ ν) (hab : a ≤ b) : Within b μ ν :=
  ⟨le_smul_mono h.1 hab, le_smul_mono h.2 hab⟩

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

lemma ae_of_le_smul {a : ℝ≥0∞} {μ ν : Measure A} (h : μ ≤ a • ν) {p : A → Prop}
    (hp : ∀ᵐ x ∂ν, p x) : ∀ᵐ x ∂μ, p x :=
  (Measure.absolutelyContinuous_of_le_smul h).ae_le hp

lemma Within.bind {a c : ℝ≥0∞} {μ ν : Measure A} {f g : A → Measure B} (hf : Measurable f)
    (hg : Measurable g) (h : Within a μ ν) (hk : ∀ᵐ x ∂ν, Within c (f x) (g x)) :
    Within (a * c) (μ.bind f) (ν.bind g) :=
  ⟨bind_le_smul hf hg h.1 (ae_of_le_smul h.1 (hk.mono fun _ hx => hx.1)),
    bind_le_smul hg hf h.2 (hk.mono fun _ hx => hx.2)⟩

lemma Within.comp {a c : ℝ≥0∞} {μ ν : Measure A} (κ η : Kernel A B) (h : Within a μ ν)
    (hk : ∀ᵐ x ∂ν, Within c (κ x) (η x)) : Within (a * c) (κ ∘ₘ μ) (η ∘ₘ ν) :=
  Within.bind κ.measurable η.measurable h hk

lemma Within.comp_same {a : ℝ≥0∞} {μ ν : Measure A} (κ : Kernel A B) (h : Within a μ ν) :
    Within a (κ ∘ₘ μ) (κ ∘ₘ ν) := by
  simpa using Within.comp (c := 1) κ κ h (Filter.Eventually.of_forall fun x => Within.refl _)

lemma Within.map {a : ℝ≥0∞} {μ ν : Measure A} {f : A → B} (hf : Measurable f) (h : Within a μ ν) :
    Within a (μ.map f) (ν.map f) := by
  constructor
  · rw [← Measure.map_smul _ hf.aemeasurable]; exact Measure.map_mono h.1 hf
  · rw [← Measure.map_smul _ hf.aemeasurable]; exact Measure.map_mono h.2 hf

end AdaptiveHints.Proof
