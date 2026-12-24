import Ml87.Common.HintMlwe.Proof.Covariance
import Ml87.Common.Tools.GaussVec
-- A copy of `Common.HintMlwe.Proof.Inner` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Scaling commutes with the cast to the reals -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal MatrixOrder

set_option linter.unusedSectionVars false

namespace Common.Gauss.HintBlock

variable {n M : ℕ}

lemma scale_cast (c : Fin 256 → ℤ) (s : Vec n ℤ) (k : Fin (n * 256)) :
    scale c (fun k => (s k : ℝ)) k = ((scale c s k : ℤ) : ℝ) := by
  simp only [scale, ringMul]
  push_cast
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

end Common.Gauss.HintBlock
