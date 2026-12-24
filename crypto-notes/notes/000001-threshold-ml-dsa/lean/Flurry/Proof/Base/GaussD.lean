import Flurry.Proof.Base.Plan
import Common.Tools.GaussMeasure

/-! # An instance on continuous Gaussians -/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

open Common
namespace Common.Gauss

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Gaussian densities -/

instance (μ s : ι → ℝ) : IsProbabilityMeasure (Gd μ s) := by unfold Gd; infer_instance

end Common.Gauss
