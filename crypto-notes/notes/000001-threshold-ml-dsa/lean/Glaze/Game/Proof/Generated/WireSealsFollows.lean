import Glaze.Game.Proof.Generated.WireSealsFollowsRun
import Glaze.Game.Proof.Generated.WireSealsFollowsOne
import Glaze.Game.Proof.Generated.WireSealsFollowsTwo
import Glaze.Game.Proof.Generated.WireSealsFollowsThree
import Glaze.Game.Proof.Generated.WireSealsFollowsLater
import Glaze.Game.Proof.Generated.WireSealsFollowsOther
/-! # The desk follows the game over the ideal service -/
namespace Glaze.Game.Generated.Seal

theorem follows_of (h : Keeps) : Follows := Follow.follows_of_steps h Follow.stepOne Follow.stepTwo Follow.stepThree Follow.stepLater Follow.stepOther

end Glaze.Game.Generated.Seal
