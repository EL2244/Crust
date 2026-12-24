import Rime.Proof.Lemmas.Binding.Defs
import Rime.Proof.Lemmas.Hints.Meas

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Classical

set_option linter.unusedSectionVars false

namespace Rime.Lemmas.Binding
open Rime.Lemmas.Hints

theorem Ex_eq_lintegral {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (p : PMF α) (f : α → ℝ≥0∞) : Ex p f = ∫⁻ a, f a ∂p.toMeasure := by
  rw [lintegral_countable', Ex]
  refine tsum_congr fun a => ?_
  rw [p.toMeasure_apply_singleton a (measurableSet_singleton a), mul_comm]

end Rime.Lemmas.Binding
