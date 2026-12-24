import RimeCapped.Proof.Rejection.Whole
import RimeCapped.Proof.Rejection.FromCore
import RimeCapped.Proof.Rejection.ToSim
import RimeCapped.Proof.Rejection.Steps
import RimeCapped.Proof.Rejection.Coins
import RimeCapped.Proof.Rejection.Offers
import RimeCapped.Proof.Rejection.Levels
import RimeCapped.Proof.Rejection.Old
import RimeCapped.Proof.Rejection.Long
import RimeCapped.Proof.Rejection.Moment
import RimeCapped.Proof.Prices.Prices
import RimeCapped.Proof.Readings.Main
/-! # Lemma 4 -/
namespace RimeCapped
open Reject
theorem rejection : Rejection :=
  rejection_of_steps fromCore toSim (steps_of readings) coins (oldBound_of readings hides) (longBound_of readings offered (levels_of prices))
    (moment_of offered (levels_of prices)) (priced_of readings prices)
end RimeCapped
