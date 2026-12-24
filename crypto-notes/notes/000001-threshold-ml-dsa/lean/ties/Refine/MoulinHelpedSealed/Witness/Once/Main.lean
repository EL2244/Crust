import Refine.MoulinHelpedSealed.Main
import Refine.MoulinHelpedSealed.Witness.Run
import Refine.MoulinHelpedSealed.Witness.Helps
import Refine.MoulinHelpedSealed.Witness.Signed
/-! # The run that signs, and forks on it -/
namespace Refine.MoulinHelpedSealed.Witness
theorem signs : SignsOnCode := signs_of onlinePart batch_holds
theorem helps : HelpsOnCode := helps_holds
theorem whole_fork : WholeFork := Fork.whole same_words signs
theorem forks_once : ForksOnce := Fork.once same_words signs
theorem draw_repeats : DrawRepeats := Fork.repeats signs
theorem signed_fork : SignedFork := Fork.signedFork same_words signs
theorem forged_inside : ForgedInside := Fork.forgedInside same_words signs
end Refine.MoulinHelpedSealed.Witness
