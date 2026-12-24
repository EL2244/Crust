import Ml87.Nilas.Proof.LeakTop
import Ml87.Nilas.Witness.Vouches
import Ml87.Nilas.Witness.Host
-- A copy of `Nilas.Witness.Leak` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Witnesses for the game with Leak -/
noncomputable section
namespace Nilas.Leak.Witness
open Common ShortLived ShortLived.Witness Nilas.Witness Classical Function FitsProof
variable {P : Params} {I : SigScheme Bytes fun _ => Out}

/-- The game can be won: with an identity scheme that binds nothing, the forger of `vouchesAreNeeded` wins for sure. -/
theorem canBeWon (P : Params) (h2 : 2 ≤ P.T) (h : P.T ≤ 128) : chance P lax 1 (quiet P lax (forger P)) = 1 := by
  rw [(covers_all P lax 1).2]
  exact le_antisymm (ENNReal.toReal_le_of_le_ofReal one_pos.le (by simpa using PMF.coe_le_one _ _))
    ((vouchesAreNeeded P h2 h).2.ge.trans (Steps.chance_le P lax 1 _))
end Nilas.Leak.Witness
