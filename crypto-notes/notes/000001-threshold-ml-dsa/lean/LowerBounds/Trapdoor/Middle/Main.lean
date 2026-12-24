import LowerBounds.Trapdoor.Middle.Proof.Free
import LowerBounds.Trapdoor.Middle.Proof.Bound
/-! # A middle layer needs more than soundness: the theorems -/
namespace LowerBounds.Trapdoor.Middle
theorem free : FreeClaim := free_claim
theorem many : ManyClaim := many_claim
theorem games : GamesClaim := games_claim
theorem bound : BoundClaim := bound_claim
theorem bits : BitsClaim := bits_claim
end LowerBounds.Trapdoor.Middle
