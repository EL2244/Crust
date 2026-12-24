import Refine.MoulinHelpedSealed.ChosenMoves.Careful.Circuits
import Refine.MoulinHelpedSealed.ChosenMoves.Careful.Passes
import Refine.MoulinHelpedSealed.ChosenMoves.Careful.Proof
import Refine.MoulinHelpedSealed.ChosenMoves.Main
/-! # The theorems for a caller that tests the public part -/
namespace Refine.MoulinHelpedSealed.ChosenMoves.Careful
open MoulinHelped.Sealed.OnBytes.ChosenMoves
theorem guard_serves : Guarded := guarded
theorem stricter_tests : Stricter := stricter
theorem unforgeable : Unforgeable := unforgeable_of ChosenMoves.unforgeable
theorem unforgeable_quantum : UnforgeableQuantum := unforgeableQuantum_of ChosenMoves.transfer Making.unforgeable_by
theorem secret : Secret := secret_of ChosenMoves.secret
theorem secret_quantum : SecretQuantum := secretQuantum_of ChosenMoves.transfer Making.secret_by
theorem secret_quantum_by_finder : SecretQuantumByFinder := byFinder_of ChosenMoves.transfer Making.secret_by_finder
theorem unforgeable_by_circuits : UnforgeableByCircuits := Shape.unforgeableBy unforgeable_quantum
theorem secret_by_circuits : SecretByCircuits := Shape.secretBy secret_quantum
theorem passes : Passes := passes_of wishes using_holds making_holds moving_holds
theorem finding_met : Found := found_of passes
theorem other_starts_drop : Drops := drops
theorem copies_fork : Forks := forks
theorem copies_fork_in_move : ForksMoving := forksMoving
end Refine.MoulinHelpedSealed.ChosenMoves.Careful
