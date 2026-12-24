import Glaze.Joined.Proof.Core.Near
import Glaze.Joined.Proof.Core.Fails
import Glaze.Joined.Proof.Core.Calls
/-! # The game on blocks: the theorems -/
namespace Glaze.Game.Joined
theorem forges : Forges := Test.forges
theorem forgerCalls : ForgerCalls := Test.forgerCalls
theorem failsAtPick : FailsAtPick := Test.failsAtPick
end Glaze.Game.Joined
