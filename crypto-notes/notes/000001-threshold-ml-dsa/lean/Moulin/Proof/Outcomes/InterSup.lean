import Moulin.Proof.Outcomes.InterBase

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Outcomes.InterD

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.Ad.Inter Moulin.Proof.Outcomes

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V D : Type} [Countable V] [Fintype D] {Y : Layout ι J}
variable {β : Type} [Fintype β] [DecidableEq β]

section Prod

lemma upd_labm_other {B B0 : β} (hB : B ≠ B0) (j : J) (a : V) (od : Option D) (o : Obs ι)
    (s : St ι J (V × D)) : upd Y B (labm (some (B0, j, a) : Move β J V) od) o s = s := by
  rcases od with _ | d
  · rw [labm_some_none, upd_none]
  · rw [labm_some, upd_other (Ne.symm hB)]

end Prod

end Moulin.Proof.Outcomes.InterD
