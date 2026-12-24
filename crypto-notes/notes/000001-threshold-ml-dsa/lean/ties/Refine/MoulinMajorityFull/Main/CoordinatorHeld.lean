import Refine.MoulinMajorityFull.Main.Coordinator
import Refine.MoulinMajorityFull.Proof.HeldCoordinatorClaims
/-! # The claims on the coordinator's code, with no premise on the reductions mod P

Each claim on the translated coordinator that takes HeldLaws holds at the class heldExt, whose reductions mod P are
the values that the translated ring/integer.rs returns (Proof.HeldLaws). The other premises of Main.Coordinator stay,
and these claims are cases of those with the premise. The coordinator's translation still calls the hand-written model
of Held. A separate claim says that this model follows the crate call by call, and no theorem puts the translated code
in its place. Proof.HeldCoordinatorClaims states the claims. -/
namespace Refine.MoulinMajorityFull
/-- The claims of coordinator_claims on code at heldExt, and that the model of Held follows ring/integer.rs call by call. -/
theorem coordinator_held : Level.CoordinatorHeld := .of coordinator_claims.steps.code.1 coordinator_claims.steps.code.2.1 coordinator_claims.steps.code.2.2 coordinator_claims.bound
end Refine.MoulinMajorityFull
