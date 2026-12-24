import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Top
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Wishes
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Using
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Making
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Replies
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Moving
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.MoveReplies
/-! # What is won on the code is won on bytes -/
namespace Refine.MoulinHelpedSealed.ChosenMoves
theorem making_holds : MakingPart := making_of repliesPart
theorem moving_holds : MovingPart := moving_of moveReplies
theorem transfer_holds : Transfer := transfer_of wishes using_holds making_holds moving_holds
end Refine.MoulinHelpedSealed.ChosenMoves
