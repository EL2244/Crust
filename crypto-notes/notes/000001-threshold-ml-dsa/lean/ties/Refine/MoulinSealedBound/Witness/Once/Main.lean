import Refine.MoulinSealedBound.Witness.Signed
/-! # The further witnesses on forks -/
namespace Refine.MoulinSealedBound.Witness
theorem forks_once : ForksOnce := Fork.once
theorem draw_repeats : DrawRepeats := Fork.repeats
theorem signed_fork : SignedFork := Fork.signedFork
theorem forged_inside : ForgedInside := Fork.forgedInside
end Refine.MoulinSealedBound.Witness
