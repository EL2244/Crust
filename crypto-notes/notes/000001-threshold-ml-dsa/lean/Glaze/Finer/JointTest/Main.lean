import Glaze.Finer.JointTest.Proof.Ends
import Glaze.Finer.JointTest.Proof.Forges
import Glaze.Finer.JointTest.Proof.Fails
-- A copy of `JointTest.Main` for cells of 11 bits and more signers.
/-! # The game on attempts: the theorems -/
namespace JointTest
theorem forges : Forges := Proof.forges
theorem forgerCalls : ForgerCalls := Proof.forgerCalls
theorem ends : Ends := Proof.ends
theorem failsAtPick : FailsAtPick := Proof.failsAtPick
end JointTest
