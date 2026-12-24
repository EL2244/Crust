import Glaze.Centred.Game.Proof.Sessions.Top
import Glaze.Centred.Game.Proof.Premises.Top
import Glaze.Centred.Game.Proof.Top
import Glaze.Centred.Game.Proof.Keys
import Glaze.Centred.JointTest.Main
import Glaze.Centred.JointTest.Near.Main
-- A copy of a part of `Glaze.Game.Main` for lists of rows, files and three widths.
/-! # Glaze over an ideal check of scores: the theorems -/
namespace Glaze.Game

theorem toKeyOnly : ToKeyOnly :=
  toKeyOnly_of JointTest.forgesNear JointTest.failsAtPick filled calling sessions Prem.premises keys
theorem forgerCounts : ForgerCounts := forgerCounts_of JointTest.forgerCalls calling
theorem exactCovers : ExactCovers := Prem.exactCovers

end Glaze.Game
