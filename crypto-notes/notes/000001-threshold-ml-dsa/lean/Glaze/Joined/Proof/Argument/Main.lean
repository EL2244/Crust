import Glaze.Joined.Proof.Argument.Lemma
import Glaze.Joined.Proof.Argument.Argues.Answer
import Glaze.Joined.Proof.Argument.Argues.Ideal
import Glaze.Joined.Proof.Argument.Argues.Order
import Glaze.Joined.Proof.Argument.Argues.Top
/-! # The argument: the theorems -/
namespace Glaze.Game.Joined

theorem argues : Argues := Arguing.argues_of_moves (fun _ _ _ _ _ _ _ _ => Arguing.board_move_of Arguing.Begins.claim) lemmaA3
theorem earlyOrder : EarlyOrder := Argument.earlyOrder

end Glaze.Game.Joined
