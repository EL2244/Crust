import Refine.MoulinSealedBound.Moves.Proof.Top
import Refine.MoulinSealedBound.Moves.Proof.Wishes
import Refine.MoulinSealedBound.Moves.Proof.Using
import Refine.MoulinSealedBound.Moves.Proof.Making
import Refine.MoulinSealedBound.Moves.Proof.Replies
import Refine.MoulinSealedBound.Moves.Proof.Moving
import Refine.MoulinSealedBound.Moves.Proof.MoveReplies
/-! # What is won on the code is won on bytes -/
namespace Refine.MoulinSealedBound.Moves
theorem making_holds : MakingPart := making_of repliesPart
theorem moving_holds : MovingPart := moving_of moveReplies
theorem transfer_holds : Transfer := transfer_of wishes using_holds making_holds moving_holds
end Refine.MoulinSealedBound.Moves
