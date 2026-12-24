import LowerBounds.Reject.Rests.Proof.All
import LowerBounds.Reject.Rests.Proof.Sixty
import LowerBounds.Reject.Rests.Proof.Pick
/-! # A test that reads one rest pays the whole root of the factor: the theorems -/
namespace LowerBounds.Reject.Rests

/-- The root of the rests' mean squared length enters the exponent of the chance of a pass. -/
theorem wholeRoot : WholeRoot := wholeRoot_holds

/-- The rests of the signers that a covered coalition misses nearly share the key. -/
theorem nearShare : NearShare := nearShare_holds

/-- At 17 of 25, held rests that nearly share the key have a mean squared length of 2.21 or more at some set. -/
theorem someLong : SomeLong := someLong_holds

/-- At 17 of 25, with tests of the class on held rests at every set, some set takes at least 60 attempts. -/
theorem sixty : Sixty := sixty_of wholeRoot_holds nearShare_holds

/-- With a pick among `I` challenges on latents, some set passes with chance at most `I / 60`. -/
theorem pickSixty : PickSixty := pickSixty_of sixty

end LowerBounds.Reject.Rests
