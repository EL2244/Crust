import JointTest.Proof.Ends
import JointTest.Proof.Forges
import JointTest.Proof.Fails
/-! # The game on attempts: the theorems -/
namespace JointTest
theorem forges : Forges := Proof.forges
theorem forgerCalls : ForgerCalls := Proof.forgerCalls
theorem ends : Ends := Proof.ends
theorem failsAtPick : FailsAtPick := Proof.failsAtPick
end JointTest
