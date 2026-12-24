import Ml87.Glaze.Centred.Game.Proof.Sessions.Top
import Ml87.Glaze.Centred.Game.Proof.Premises.Top
import Ml87.Glaze.Centred.Game.Proof.Top
import Ml87.Glaze.Centred.Game.Proof.Keys
import Ml87.Glaze.Centred.JointTest.Main
import Ml87.Glaze.Centred.JointTest.Near.Main
-- A copy of `Glaze.Centred.Game.Main` at the constants of ML-DSA-87.
/-! # Glaze over an ideal check of scores: the theorems -/
namespace Glaze.Game

theorem toKeyOnly : ToKeyOnly :=
  toKeyOnly_of JointTest.forgesNear JointTest.failsAtPick filled calling sessions Prem.premises keys
theorem forgerCounts : ForgerCounts := forgerCounts_of JointTest.forgerCalls calling
theorem exactCovers : ExactCovers := Prem.exactCovers

end Glaze.Game
