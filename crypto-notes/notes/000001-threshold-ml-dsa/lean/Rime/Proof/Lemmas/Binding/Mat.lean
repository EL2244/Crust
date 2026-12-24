import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Lemmas.Hints.RoundD

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Classical

set_option linter.unusedSectionVars false

namespace Rime.Lemmas.Binding
open Rime.Lemmas.Hints

variable {ι Cl U1 Kt D1 : Type} [Fintype ι] [DecidableEq ι] [Fintype Cl] [DecidableEq Cl] [Fintype Kt]
  [DecidableEq Kt] [Fintype U1] [Nonempty U1]

noncomputable def gaussPMF {s : ι → ℝ} (hs : ∀ i, 0 < s i) : PMF (ι → ℤ) :=
  have := isProbabilityMeasure_D hs (fun _ => 0)
  (D s fun _ => 0).toPMF

theorem gaussPMF_toMeasure {s : ι → ℝ} (hs : ∀ i, 0 < s i) : (gaussPMF hs).toMeasure = D s fun _ => 0 := by
  simp only [gaussPMF, Measure.toPMF_toMeasure]

end Rime.Lemmas.Binding
