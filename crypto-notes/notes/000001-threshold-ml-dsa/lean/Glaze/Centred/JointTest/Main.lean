import Glaze.Centred.JointTest.Proof.Ends
import Glaze.Centred.JointTest.Proof.Forges
import Glaze.Centred.JointTest.Proof.Fails
-- A copy of `JointTest.Main` for lists of rows, files and three widths.
/-! # The game on attempts: the theorems -/
namespace JointTest
theorem forges : Forges := Proof.forges
theorem forgerCalls : ForgerCalls := Proof.forgerCalls
theorem ends : Ends := Proof.ends
theorem failsAtPick : FailsAtPick := Proof.failsAtPick
end JointTest
