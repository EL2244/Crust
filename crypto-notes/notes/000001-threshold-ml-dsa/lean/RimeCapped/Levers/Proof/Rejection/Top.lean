import RimeCapped.Levers.Proof.Rejection.Whole
import RimeCapped.Levers.Proof.Rejection.FromCore
import RimeCapped.Levers.Proof.Rejection.ToSim
import RimeCapped.Levers.Proof.Rejection.Steps
import RimeCapped.Levers.Proof.Rejection.Coins
import RimeCapped.Levers.Proof.Rejection.Tried
import RimeCapped.Levers.Proof.Rejection.Offers
import RimeCapped.Levers.Proof.Rejection.Levels
import RimeCapped.Levers.Proof.Rejection.Old
import RimeCapped.Levers.Proof.Rejection.Long
import RimeCapped.Levers.Proof.Rejection.Moment
import RimeCapped.Levers.Proof.Prices.Prices
import RimeCapped.Levers.Proof.Readings.Main
/-! # Ideal rejection under a pick -/
namespace RimeCapped.Levers
open Levers.Reject
theorem rejection : Rejection :=
  rejection_of_steps fromCore toSim (steps_of readings) coins tried (oldBound_of readings hides) (longBound_of readings offered (levels_of prices))
    (moment_of offered (levels_of prices)) (priced_of readings prices)
end RimeCapped.Levers
