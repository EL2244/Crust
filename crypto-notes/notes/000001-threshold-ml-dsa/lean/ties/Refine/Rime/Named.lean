import Refine.Rime.Standard
import Refine.Rime.Proof.Named
/-! # The bounds on forgery for the crate rime hold where an approval names its key -/
namespace Rime.Tie
/-- An approval for one key signs under no other key of the description, at three more calls of a hash for each message. -/
theorem namedApprovals : Named.Claim := fun h =>
  have s := Named.same (refines.1 h).1; ⟨s, Named.bounded s (atVerify.1 h).2.2⟩
end Rime.Tie
