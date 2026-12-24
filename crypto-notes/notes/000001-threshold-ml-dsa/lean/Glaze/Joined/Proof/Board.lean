import Glaze.Joined.Proof.Core.Main
import Glaze.Joined.Proof.Ends.Main
import Glaze.Joined.Proof.Session.Main
import Glaze.Joined.Proof.Premises.Main
import Glaze.Joined.Proof.Pool.Main
import Glaze.Joined.Proof.Trials.Main
import Glaze.Joined.Proof.Figures.Main
import Glaze.Joined.Proof.Ripple.Main
import Glaze.Joined.Proof.Argument.Main
import Glaze.Joined.Proof.Whole.Boarded
import Glaze.Joined.Proof.Whole.ToBoard
/-! # The layers from the board down, joined -/
namespace Glaze.Game.Joined

theorem toKeyOnly : ToKeyOnly := toKeyOnly_of forges failsAtPick
theorem forgerCounts : ForgerCounts := forgerCounts_of forgerCalls
theorem overBoard : Boarded := boarded_of ideally recastCounts realizes toKeyOnly forgerCounts figured rippled readingHolds ends
theorem toBoard : ToBoard := toBoard_of argues

end Glaze.Game.Joined
