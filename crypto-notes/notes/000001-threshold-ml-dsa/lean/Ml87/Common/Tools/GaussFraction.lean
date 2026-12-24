import Ml87.Common.Hardness
import Ml87.Common.Tools.GaussVec
import Ml87.Common.Tools.GaussHintOne
-- A copy of `Common.Tools.GaussFraction` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # A continuous Gaussian with equal widths as a Gaussian on a vector -/
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
namespace Common.Gauss
open OneHint
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma normal_eq_Gd (n : ℕ) (a : ℝ) : normal n a = Gd 0 (fun _ : Fin (n * 256) => a) := by
  unfold normal Gd
  congr 1
  funext i
  congr 1
  apply NNReal.eq
  rw [Real.toNNReal_of_nonneg (sq_nonneg a)]
  rfl

end Common.Gauss
