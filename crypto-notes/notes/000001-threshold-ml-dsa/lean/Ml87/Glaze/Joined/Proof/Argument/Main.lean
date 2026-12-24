import Ml87.Glaze.Joined.Proof.Argument.Lemma
import Ml87.Glaze.Joined.Proof.Argument.Argues.Answer
import Ml87.Glaze.Joined.Proof.Argument.Argues.Ideal
import Ml87.Glaze.Joined.Proof.Argument.Argues.Order
import Ml87.Glaze.Joined.Proof.Argument.Argues.Top
-- A copy of `Glaze.Joined.Proof.Argument.Main` at the constants of ML-DSA-87.
/-! # The argument: the theorems -/
namespace Glaze.Game.Joined

theorem argues : Argues := Arguing.argues_of_moves (fun _ _ _ _ _ _ _ _ => Arguing.board_move_of Arguing.Begins.claim) lemmaA3
theorem earlyOrder : EarlyOrder := Argument.earlyOrder

end Glaze.Game.Joined
