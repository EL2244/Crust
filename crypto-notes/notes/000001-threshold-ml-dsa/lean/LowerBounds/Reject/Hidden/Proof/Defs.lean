import LowerBounds.Reject.Hidden.Statement
/-! # The bound for mixtures, on the deficit -/
noncomputable section
namespace LowerBounds.Reject.Hidden
open MeasureTheory Real

/-- `Mixtures` with the deficit in place of the cut. -/
def MixDeficit : Prop :=
  ∀ (d : ℕ) (t : Test d) (I : Type) [MeasurableSpace I] (μ : Measure I) [IsProbabilityMeasure μ] (P : I → Pattern d)
    (B M s δ δ₁ : ℝ), Measurable (fun p : I × Space d => (P p.1).val p.2) → 0 < M → 0 < s → s < 1 →
    0 ≤ δ → δ < 1 → 0 ≤ δ₁ → δ₁ < 1 → (∀ i, (P i).spread s ≤ ENNReal.ofReal δ ∧ (P i).spread 1 ≤ ENNReal.ofReal δ₁) →
    ENNReal.ofReal ((1 - δ) / (1 + δ₁)) * deficit (B * √(1 - s ^ 2)) (M / ((1 - δ) / (1 + δ₁))) ≤ t.error B M (mix μ P)

end LowerBounds.Reject.Hidden
