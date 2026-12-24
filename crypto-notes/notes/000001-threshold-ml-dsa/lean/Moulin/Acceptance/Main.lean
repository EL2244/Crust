import Moulin.Proof.Acceptance
import Moulin.OneBlock.Whole
/-! # How often the test accepts: the theorems -/
namespace Moulin

theorem acceptance_public : Acceptance.Public := Acceptance.claim.1
theorem acceptance_real : Acceptance.Real := Acceptance.claim.2 OneBlock.holds.2
end Moulin
