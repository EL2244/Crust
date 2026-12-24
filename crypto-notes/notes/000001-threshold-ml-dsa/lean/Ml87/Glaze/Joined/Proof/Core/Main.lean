import Ml87.Glaze.Joined.Proof.Core.Near
import Ml87.Glaze.Joined.Proof.Core.Fails
import Ml87.Glaze.Joined.Proof.Core.Calls
-- A copy of `Glaze.Joined.Proof.Core.Main` at the constants of ML-DSA-87.
/-! # The game on blocks: the theorems -/
namespace Glaze.Game.Joined
theorem forges : Forges := Test.forges
theorem forgerCalls : ForgerCalls := Test.forgerCalls
theorem failsAtPick : FailsAtPick := Test.failsAtPick
end Glaze.Game.Joined
