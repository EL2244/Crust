import Refine.GraupelReshare.Main
import Refine.GraupelReshare.Marked.Proof.Bound
import Refine.GraupelReshare.Marked.Proof.Witness
/-! # The game with the last call of a move: the theorems -/
namespace Refine.GraupelReshare.Marked
theorem unforgeable : UnforgeableMarked := unforgeableMarked_of Refine.Graupel.Main.parties Main.participants
theorem extends_game : ExtendsMarked := Witness.extending
theorem takes_last : TakesLast := Witness.takesLast Main.participants
end Refine.GraupelReshare.Marked
