import Refine.MoulinSealedBound.ChosenMoves.Careful.Circuits
import Refine.MoulinSealedBound.ChosenMoves.Careful.Passes
import Refine.MoulinSealedBound.ChosenMoves.Careful.Proof
import Refine.MoulinSealedBound.ChosenMoves.Main
/-! # The theorems for a caller that tests the public part -/
namespace Refine.MoulinSealedBound.ChosenMoves.Careful
open MoulinMajority.Sealed.OnBytes.ChosenMoves
theorem guard_serves : Guarded := guarded
theorem stricter_tests : Stricter := stricter
theorem unforgeable : Unforgeable := unforgeable_of ChosenMoves.unforgeable
theorem unforgeable_quantum : UnforgeableQuantum := unforgeableQuantum_of ChosenMoves.transfer Making.unforgeable_here_by
theorem secret : Secret := secret_of ChosenMoves.secret
theorem secret_quantum : SecretQuantum := secretQuantum_of ChosenMoves.transfer Making.secret_by
theorem unforgeable_by_circuits : UnforgeableByCircuits := Shape.unforgeableBy unforgeable_quantum
theorem secret_by_circuits : SecretByCircuits := Shape.secretBy secret_quantum
theorem passes : Passes := passes_of wishes using_holds making_holds moving_holds
theorem finding_met : Found := found_of passes
theorem other_starts_drop : Drops := drops
theorem copies_fork : Forks := forks
end Refine.MoulinSealedBound.ChosenMoves.Careful
