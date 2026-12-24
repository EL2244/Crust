import Refine.MoulinHelpedSealed.ChosenMoves.Proof.MovingOpens
import Refine.MoulinHelpedSealed.ChosenMoves.Inner.MoveClaim
/-! # Resharing: the whole claim -/
namespace Refine.MoulinHelpedSealed.ChosenMoves
/-- Resharing, from the values of wishes and the claims on replies. -/
theorem movingPart (Wp : WishPart) (Fp : FurtherPart) (R : MoveReplies) : MovingPart := fun G M hS =>
  let ⟨_, B⟩ := R G M hS; have I := Helped.ShutMove.moving G M.X hS.laid hS.sized hS.wide
  ⟨_, Machine.move_lasts Wp B, fun _ la => ⟨Machine.move_opens Wp Fp hS I B la, Machine.move_feeds I B Wp hS, nofun⟩⟩
theorem moving_of (R : MoveReplies) : MovingPart := movingPart wishes further R
end Refine.MoulinHelpedSealed.ChosenMoves
