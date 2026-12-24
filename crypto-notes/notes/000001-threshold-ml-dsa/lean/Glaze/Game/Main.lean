import Glaze.Game.Proof.Sessions.Top
import Glaze.Game.Proof.Premises.Top
import Glaze.Game.Proof.Continuous
import Glaze.Game.Proof.GridRows
import JointTest.Main
import JointTest.Near.Main
/-! # Glaze over an ideal check of scores: the theorems -/
namespace Glaze.Game

theorem toKeyOnly : ToKeyOnly :=
  toKeyOnly_of JointTest.forgesNear JointTest.failsAtPick filled calling sessions Prem.premises keys
theorem toLattices : ToLattices := toLattices_of toKeyOnly JointTest.ends keys
theorem forgerCounts : ForgerCounts := forgerCounts_of JointTest.forgerCalls calling
theorem toGrid : ToGrid := toGrid_of toKeyOnly JointTest.ends
theorem toContinuous : ToContinuous := toContinuous_of toKeyOnly JointTest.ends
theorem gridLink : GridLink := grid_link
theorem fractionsBlind : FractionsBlind := fractions_blind
theorem wellDefined : Defined := defined
theorem budget : Budget := rows_budget
theorem keeps : Keeps := trials_kept
theorem exactCovers : ExactCovers := Prem.exactCovers

end Glaze.Game
