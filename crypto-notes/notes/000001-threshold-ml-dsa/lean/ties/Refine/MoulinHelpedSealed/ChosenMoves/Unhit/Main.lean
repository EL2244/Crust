import Refine.MoulinHelpedSealed.ChosenMoves.Unhit.Proof
import Refine.MoulinHelpedSealed.ChosenMoves.Unhit.Run
/-! # The game with key runs on the code, with no copy and no repeated draw: the theorems -/
namespace Refine.MoulinHelpedSealed.ChosenMoves.Unhit.Main
theorem transfer : Transfer := Unhit.transfer
theorem unforgeable : Unforgeable := Unhit.unforgeable
theorem unforgeable_quantum : UnforgeableQuantum := Unhit.quantum
theorem secret : Secret := Unhit.secret
theorem signs_clean : SignsClean := Unhit.signs_clean
theorem plain : Plain := Unhit.plain
theorem plain_quantum : PlainQuantum := Unhit.plain_quantum
end Refine.MoulinHelpedSealed.ChosenMoves.Unhit.Main
