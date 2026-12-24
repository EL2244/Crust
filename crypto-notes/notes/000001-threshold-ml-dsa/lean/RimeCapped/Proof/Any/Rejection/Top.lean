import RimeCapped.Proof.Any.Rejection.Whole
import RimeCapped.Proof.Any.Rejection.Keeps
import RimeCapped.Proof.Any.Rejection.FromCore
import RimeCapped.Proof.Any.Rejection.Hides
import RimeCapped.Proof.Any.Rejection.Steps
import RimeCapped.Proof.Any.Rejection.Rests
import RimeCapped.Proof.Any.Rejection.Levels
import RimeCapped.Proof.Any.Rejection.Old
import RimeCapped.Proof.Any.Rejection.Long
import RimeCapped.Proof.Any.Rejection.Peel
import RimeCapped.Proof.Any.Rejection.Priced
import RimeCapped.Proof.Any.Rejection.Moment
import RimeCapped.Proof.Any.Rejection.Summed
import RimeCapped.Proof.Any.Rejection.Coins
import RimeCapped.Proof.Any.Rejection.ToSim
import RimeCapped.Proof.Prices.Prices
import RimeCapped.Proof.Readings.Main
/-! # Lemma 3 for any signer set -/
namespace RimeCapped.Any
open Teams
theorem rejection : Rejection :=
  rejection_of_steps (fromCore_of keeps) (hides_of keeps) (steps_of readings) (oldBound_of readings keeps (hides_of keeps))
    (longBound_of readings keeps (levels_of prices)) (priced_of readings prices keeps) (moment_of prices keeps (levels_of prices))
    (summed_of keeps peel) (coins_of keeps) (toSim_of keeps rests)
end RimeCapped.Any
