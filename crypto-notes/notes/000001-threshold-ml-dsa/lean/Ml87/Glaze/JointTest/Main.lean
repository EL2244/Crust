import Ml87.Glaze.JointTest.Proof.Ends
import Ml87.Glaze.JointTest.Proof.Forges
import Ml87.Glaze.JointTest.Proof.Fails
-- A copy of `JointTest.Main`, cut to what is used here, with no constant changed. It reads ML-DSA-87 through its imports.
/-! # The game on attempts: the theorems -/
namespace JointTest
theorem forges : Forges := Proof.forges
theorem forgerCalls : ForgerCalls := Proof.forgerCalls
theorem ends : Ends := Proof.ends
theorem failsAtPick : FailsAtPick := Proof.failsAtPick
end JointTest
