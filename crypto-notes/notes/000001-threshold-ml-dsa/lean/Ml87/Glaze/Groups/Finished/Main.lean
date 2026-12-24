import Ml87.Glaze.Groups.Finished.Proof.Points
import Ml87.Glaze.Groups.Finished.Proof.Reader
/-! # Glaze on finished coins: the theorems

Counting and algebra from Lemmas Z2 to Z4 of proofs/glaze-finished-coins.md. No game joins them, and Theorem Z is not claimed. -/
namespace Ml87.Glaze.Groups.Finished

theorem quorum : _root_.Glaze.Game.Finished.Quorum := _root_.Glaze.Game.Finished.quorum_holds
theorem oneReader : _root_.Glaze.Game.Finished.OneReader := _root_.Glaze.Game.Finished.oneReader
theorem points : _root_.Glaze.Game.Finished.Points := _root_.Glaze.Game.Finished.points
theorem pads : _root_.Glaze.Game.Finished.Pads := _root_.Glaze.Game.Finished.pads
theorem shares : _root_.Glaze.Game.Finished.Shares := _root_.Glaze.Game.Finished.shares
theorem check : _root_.Glaze.Game.Finished.Check := _root_.Glaze.Game.Finished.check

end Ml87.Glaze.Groups.Finished
