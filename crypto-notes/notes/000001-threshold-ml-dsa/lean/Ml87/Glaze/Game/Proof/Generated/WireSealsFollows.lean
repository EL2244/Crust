import Ml87.Glaze.Game.Proof.Generated.WireSealsFollowsRun
import Ml87.Glaze.Game.Proof.Generated.WireSealsFollowsOne
import Ml87.Glaze.Game.Proof.Generated.WireSealsFollowsTwo
import Ml87.Glaze.Game.Proof.Generated.WireSealsFollowsThree
import Ml87.Glaze.Game.Proof.Generated.WireSealsFollowsLater
import Ml87.Glaze.Game.Proof.Generated.WireSealsFollowsOther
-- A copy of `Glaze.Game.Proof.Generated.WireSealsFollows` at the constants of ML-DSA-87.
/-! # The desk follows the game over the ideal service -/
namespace Glaze.Game.Generated.Seal

theorem follows_of (h : Keeps) : Follows := Follow.follows_of_steps h Follow.stepOne Follow.stepTwo Follow.stepThree Follow.stepLater Follow.stepOther

end Glaze.Game.Generated.Seal
