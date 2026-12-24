import Moulin.Model.Renyi.Defs

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Clip

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def sm (ρ : ℝ) (Φ : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∫ z, Φ (x + √(1 - ρ ^ 2) • z) ∂(γ ι)

end Moulin.Proof.Renyi.Clip
