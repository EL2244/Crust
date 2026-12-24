import Ml87.Nilas.Witness.Late
import Ml87.Nilas.Proof.CountSplits
-- A copy of `Nilas.Witness.Count` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Witnesses for approvals counted at Answer -/
noncomputable section
namespace Nilas.Count.Witness
open Common ShortLived Nilas.Witness Classical Function

/-- The win can be met: with an identity scheme that binds nothing, the forger of `vouchesAreNeeded` wins for sure. -/
theorem canBeWon (P : Params) (h2 : 2 ≤ P.T) (h : P.T ≤ 128) : chance P lax 1 (Leak.quiet P lax (forger P)) = 1 :=
  le_antisymm (ENNReal.toReal_le_of_le_ofReal one_pos.le (by simpa using PMF.coe_le_one _ _))
    ((Late.Witness.canBeWon P h2 h).ge.trans (((LateSteps.coversL P lax 1).1 _).trans (covers_all P lax 1 _).2))
end Nilas.Count.Witness
