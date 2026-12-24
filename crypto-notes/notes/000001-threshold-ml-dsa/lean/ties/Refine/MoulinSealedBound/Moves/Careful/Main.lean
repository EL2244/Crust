import Refine.MoulinSealedBound.Moves.Careful.Circuits
import Refine.MoulinSealedBound.Moves.Careful.Passes
import Refine.MoulinSealedBound.Moves.Careful.Proof
import Refine.MoulinSealedBound.Moves.Main
/-! # The theorems for a caller that tests the public part -/
namespace Refine.MoulinSealedBound.Moves.Careful
open MoulinMajority.Sealed.OnBytes.Moves
theorem guard_serves : Guarded := guarded
theorem stricter_tests : Stricter := stricter
theorem unforgeable : Unforgeable := unforgeable_of Moves.unforgeable
theorem unforgeable_quantum : UnforgeableQuantum := unforgeableQuantum_of Moves.transfer Making.unforgeable_here_by
theorem secret : Secret := secret_of Moves.secret
theorem secret_quantum : SecretQuantum := secretQuantum_of Moves.transfer Making.secret_by
theorem unforgeable_by_circuits : UnforgeableByCircuits := Shape.unforgeableBy unforgeable_quantum
theorem secret_by_circuits : SecretByCircuits := Shape.secretBy secret_quantum
theorem passes : Passes := passes_of wishes using_holds making_holds moving_holds
theorem finding_met : Found := found_of passes
theorem other_starts_drop : Drops := drops
theorem copies_fork : Forks := forks
end Refine.MoulinSealedBound.Moves.Careful
