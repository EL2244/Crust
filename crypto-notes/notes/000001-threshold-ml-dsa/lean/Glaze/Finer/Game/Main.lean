import Glaze.Finer.Game.Proof.Sessions.Top
import Glaze.Finer.Game.Proof.Premises.Top
import Glaze.Finer.Game.Proof.Top
import Glaze.Finer.Game.Proof.Keys
import Glaze.Finer.JointTest.Main
import Glaze.Finer.JointTest.Near.Main
-- A copy of a part of `Glaze.Game.Main` for cells of 11 bits and more signers.
/-! # Glaze over an ideal check of scores: the theorems -/
namespace Glaze.Game

theorem toKeyOnly : ToKeyOnly :=
  toKeyOnly_of JointTest.forgesNear JointTest.failsAtPick filled calling sessions Prem.premises keys
theorem forgerCounts : ForgerCounts := forgerCounts_of JointTest.forgerCalls calling
theorem exactCovers : ExactCovers := Prem.exactCovers

end Glaze.Game
