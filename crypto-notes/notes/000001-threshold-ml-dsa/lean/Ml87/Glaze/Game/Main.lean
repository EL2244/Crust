import Ml87.Glaze.Game.Proof.Sessions.Top
import Ml87.Glaze.Game.Proof.Premises.Top
import Ml87.Glaze.Game.Proof.Top
import Ml87.Glaze.Game.Proof.Keys
import Ml87.Glaze.JointTest.Main
import Ml87.Glaze.JointTest.Near.Main
-- A copy of a part of `Glaze.Game.Main` at the constants of ML-DSA-87.
/-! # Glaze over an ideal check of scores: the theorems -/
namespace Glaze.Game

theorem toKeyOnly : ToKeyOnly :=
  toKeyOnly_of JointTest.forgesNear JointTest.failsAtPick filled calling sessions Prem.premises keys
theorem toLattices : ToLattices := toLattices_of toKeyOnly JointTest.ends keys
theorem forgerCounts : ForgerCounts := forgerCounts_of JointTest.forgerCalls calling
theorem exactCovers : ExactCovers := Prem.exactCovers

end Glaze.Game
