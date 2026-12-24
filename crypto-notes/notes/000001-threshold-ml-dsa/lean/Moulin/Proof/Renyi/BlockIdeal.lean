import Moulin.Proof.Renyi.BlockIdealA

open MeasureTheory ProbabilityTheory Matrix Finset

namespace Moulin.Proof.Renyi

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma dep_shift {S : Finset ι} {f : (ι → ℝ) → ℝ} (d : Dep S f) (x : ι → ℝ) (s : ℝ) :
    Dep S fun z => f (x + s • z) := fun y y' h => d _ _ fun a ha => by simp [h a ha]

end Moulin.Proof.Renyi
