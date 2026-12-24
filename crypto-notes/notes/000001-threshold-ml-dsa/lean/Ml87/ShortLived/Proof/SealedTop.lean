import Ml87.ShortLived.Proof.SealedCheck
import Ml87.ShortLived.Proof.SealedTrue
import Ml87.ShortLived.Proof.SealedFalse
import Ml87.ShortLived.Proof.SealedHidden
import Ml87.ShortLived.Proof.SealedRepeat
import Common.OracleGames.Proof.Chains
-- A copy of `ShortLived.Proof.SealedTop` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The proof of `Shown.Carry` -/
noncomputable section
namespace ShortLived
open Common Common.Hop Classical Function
open scoped ENNReal

theorem Shown.carry : Shown.Carry := fun St Sd Y _ _ _ ν m D =>
  ⟨_, _, Shown.host ν m, Shown.out ν m, Shown.host_ok ν m, Shown.secret St Sd Y ν m,
    (Shown.repeats St Sd Y ν m D).trans (add_le_add (Shown.composed St Sd Y ν m D) le_rfl), Shown.later St Sd Y ν m D⟩

end ShortLived
