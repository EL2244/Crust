import Refine.MoulinSealedBound.ChosenMoves.Proof.Top
import Refine.MoulinSealedBound.ChosenMoves.Proof.Wishes
import Refine.MoulinSealedBound.ChosenMoves.Proof.Using
import Refine.MoulinSealedBound.ChosenMoves.Proof.Making
import Refine.MoulinSealedBound.ChosenMoves.Proof.Replies
import Refine.MoulinSealedBound.ChosenMoves.Proof.Moving
import Refine.MoulinSealedBound.ChosenMoves.Proof.MoveReplies
/-! # What is won on the code is won on bytes -/
namespace Refine.MoulinSealedBound.ChosenMoves
theorem making_holds : MakingPart := making_of repliesPart
theorem moving_holds : MovingPart := moving_of moveReplies
theorem transfer_holds : Transfer := transfer_of wishes using_holds making_holds moving_holds
end Refine.MoulinSealedBound.ChosenMoves
