import RimeCapped.Levers.Proof.Any.Rejection.Whole
import RimeCapped.Levers.Proof.Any.Rejection.Keeps
import RimeCapped.Levers.Proof.Any.Rejection.FromCore
import RimeCapped.Levers.Proof.Any.Rejection.Hides
import RimeCapped.Levers.Proof.Any.Rejection.Steps
import RimeCapped.Levers.Proof.Any.Rejection.Rests
import RimeCapped.Levers.Proof.Any.Rejection.Levels
import RimeCapped.Levers.Proof.Any.Rejection.Old
import RimeCapped.Levers.Proof.Any.Rejection.Long
import RimeCapped.Levers.Proof.Any.Rejection.Peel
import RimeCapped.Levers.Proof.Any.Rejection.Priced
import RimeCapped.Levers.Proof.Any.Rejection.Moment
import RimeCapped.Levers.Proof.Any.Rejection.Summed
import RimeCapped.Levers.Proof.Any.Rejection.Coins
import RimeCapped.Levers.Proof.Any.Rejection.ToSim
import RimeCapped.Levers.Proof.Any.Rejection.Tried
import RimeCapped.Levers.Proof.Prices.Prices
import RimeCapped.Levers.Proof.Readings.Main
/-! # Lemma 3 for any signer set, under a pick -/
namespace RimeCapped.Levers.Any
open Teams
theorem rejection : Rejection :=
  rejection_of_steps (fromCore_of keeps) (hides_of keeps) (steps_of readings) (oldBound_of readings keeps (hides_of keeps))
    (longBound_of readings keeps (levels_of prices)) (priced_of readings prices keeps) (moment_of prices keeps (levels_of prices))
    (summed_of keeps peel) (coins_of keeps) (tried_of keeps) (toSim_of keeps rests)
end RimeCapped.Levers.Any
