import Ml87.Glaze.Centred.JointTest.Proof.Ends
import Ml87.Glaze.Centred.JointTest.Proof.Forges
import Ml87.Glaze.Centred.JointTest.Proof.Fails
-- A copy of `Glaze.Centred.JointTest.Main` at the constants of ML-DSA-87.
/-! # The game on attempts: the theorems -/
namespace JointTest
theorem forges : Forges := Proof.forges
theorem forgerCalls : ForgerCalls := Proof.forgerCalls
theorem ends : Ends := Proof.ends
theorem failsAtPick : FailsAtPick := Proof.failsAtPick
end JointTest
