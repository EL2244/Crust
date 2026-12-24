import Rime.Proof.Lemmas.Hints.Meas

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Classical

set_option linter.unusedSectionVars false

namespace Rime.Lemmas.Binding
open Rime.Lemmas.Hints

variable {ι Cl : Type} [Fintype ι] [DecidableEq ι] [Fintype Cl] [DecidableEq Cl]

theorem measurable_realMap : Measurable fun x : (ι → ℤ) × (ι → ℝ) => (x.1, fun i => (x.1 i : ℝ) + x.2 i) :=
  measurable_fst.prodMk (Measurable.of_eval fun i =>
    ((measurable_of_countable fun z : ι → ℤ => (z i : ℝ)).comp measurable_fst).add
      ((measurable_pi_apply i).comp measurable_snd))

end Rime.Lemmas.Binding
