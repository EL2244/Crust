import Refine.Rime.Main
import Refine.Rime.Proof.Standard
import Refine.Rime.Witness.Standard
/-! # The bounds on forgery for the crate rime hold at Verify of FIPS 204 -/
namespace Rime.Tie
/-- A forgery that Verify of FIPS 204 accepts, with bounded loops, is a forgery in the game on the code. -/
theorem atVerify : Standard.Claim :=
  ⟨fun h => ⟨Standard.below, Standard.pinned, Standard.bounded (refines.1 h).2.2.2.2.2.1⟩, by decide⟩
/-- The win at Verify holds on one table, at toy functions. -/
theorem atVerifyMet : Witness.Standard.Holds := Witness.Standard.holds
end Rime.Tie
