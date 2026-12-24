import Glaze.Finer.Game.Proof.Generated.WireSealsFollowsRun
import Glaze.Finer.Game.Proof.Generated.WireSealsFollowsOne
import Glaze.Finer.Game.Proof.Generated.WireSealsFollowsTwo
import Glaze.Finer.Game.Proof.Generated.WireSealsFollowsThree
import Glaze.Finer.Game.Proof.Generated.WireSealsFollowsLater
import Glaze.Finer.Game.Proof.Generated.WireSealsFollowsOther
-- A copy of `Glaze.Game.Proof.Generated.WireSealsFollows` for cells of 11 bits and more signers.
/-! # The desk follows the game over the ideal service -/
namespace Glaze.Game.Generated.Seal

theorem follows_of (h : Keeps) : Follows := Follow.follows_of_steps h Follow.stepOne Follow.stepTwo Follow.stepThree Follow.stepLater Follow.stepOther

end Glaze.Game.Generated.Seal
