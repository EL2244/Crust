import Mathlib
/-! # One step of the view as a kernel

The strategy is classical: it chooses one of countably many actions from the history, its coins are drawn at the start, and
the noise of each step is fresh. This file shows mass at most 1, and Moulin/Witness/Tilt that both processes have mass 1. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Moulin.Proof.Renyi

variable {A M : Type} [MeasurableSpace A] [MeasurableSpace M]

variable {V : Type} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The step that runs the action chosen from the history. -/
noncomputable def stepK (m : V → Measure M) {H : Type} [MeasurableSpace H] (ch : H → V)
    (hch : Measurable ch) : Kernel H M := (Kernel.ofFunOfCountable m).comap ch hch

lemma stepK_finite (m : V → Measure M) (hm : ∀ v, m v Set.univ ≤ 1) {H : Type} [MeasurableSpace H]
    (ch : H → V) (hch : Measurable ch) : IsFiniteKernel (stepK m ch hch) :=
  ⟨⟨1, ENNReal.one_lt_top, fun x => hm (ch x)⟩⟩

end Moulin.Proof.Renyi
