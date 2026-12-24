import Graupel.Statement.RejectionAbstract
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset

namespace Mldsa.LawG

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma dep_shift {S : Finset ι} {f : (ι → ℝ) → ℝ} (d : Reads S f) (x : ι → ℝ) (s : ℝ) :
    Reads S fun z => f (x + s • z) := fun y y' h => d _ _ fun a ha => by simp [h a ha]

end Mldsa.LawG
