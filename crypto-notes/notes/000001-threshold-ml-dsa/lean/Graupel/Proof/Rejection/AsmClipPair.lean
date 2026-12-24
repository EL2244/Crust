import Graupel.Statement.RejectionAbstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Clip

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def sm (ρ : ℝ) (Φ : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∫ z, Φ (x + √(1 - ρ ^ 2) • z) ∂(Graupel.Rejection.Abstract.gaussian ι)

end Mldsa.LawG.Clip
