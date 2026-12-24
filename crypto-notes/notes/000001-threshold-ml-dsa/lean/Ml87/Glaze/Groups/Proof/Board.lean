import Ml87.Glaze.Joined.Proof.Core.Main
import Ml87.Glaze.Groups.Proof.Key.Ends
import Ml87.Glaze.Groups.Proof.Session.Main
import Ml87.Glaze.Groups.Proof.Premises.Main
import Ml87.Glaze.Groups.Proof.Pool.Main
import Ml87.Glaze.Groups.Proof.Trials.Main
import Ml87.Glaze.Groups.Proof.Figures.Main
import Ml87.Glaze.Groups.Proof.Ripple.Main
import Ml87.Glaze.Groups.Proof.Argument.Main
import Ml87.Glaze.Groups.Proof.Whole.Boarded
import Ml87.Glaze.Groups.Proof.Whole.ToBoard
-- A copy of `Ml87.Glaze.Joined.Proof.Board` for keys on small groups.
/-! # The layers from the board down, joined -/
namespace Glaze.Game.Joined

theorem toKeyOnly : ToKeyOnly := toKeyOnly_of forges failsAtPick
theorem forgerCounts : ForgerCounts := forgerCounts_of forgerCalls
theorem overBoard : Boarded := boarded_of ideally recastCounts realizes toKeyOnly forgerCounts figured rippled readingHolds ends
theorem toBoard : ToBoard := toBoard_of argues

end Glaze.Game.Joined
