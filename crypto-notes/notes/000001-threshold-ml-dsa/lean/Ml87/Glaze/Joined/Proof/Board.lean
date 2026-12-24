import Ml87.Glaze.Joined.Proof.Core.Main
import Ml87.Glaze.Joined.Proof.Grid.Main
import Ml87.Glaze.Joined.Proof.Session.Main
import Ml87.Glaze.Joined.Proof.Premises.Main
import Ml87.Glaze.Joined.Proof.Pool.Main
import Ml87.Glaze.Joined.Proof.Trials.Main
import Ml87.Glaze.Joined.Proof.Figures.Main
import Ml87.Glaze.Joined.Proof.Ripple.Main
import Ml87.Glaze.Joined.Proof.Argument.Main
import Ml87.Glaze.Joined.Proof.Whole.Boarded
import Ml87.Glaze.Joined.Proof.Whole.ToBoard
-- A copy of `Glaze.Joined.Proof.Board` at the constants of ML-DSA-87.
/-! # The layers from the board down, joined -/
namespace Glaze.Game.Joined

theorem toKeyOnly : ToKeyOnly := toKeyOnly_of forges failsAtPick
theorem forgerCounts : ForgerCounts := forgerCounts_of forgerCalls
theorem overBoard : Boarded := boarded_of ideally recastCounts realizes toKeyOnly forgerCounts figured rippled readingHolds ends
theorem toBoard : ToBoard := toBoard_of argues

end Glaze.Game.Joined
