import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Joined
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Reduced
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.More
/-! # The theorems on key runs under the sealed layer with a KEM that all can run -/
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Main
theorem unforgeable : Unforgeable := unforgeable_of (steps Solve.reduced) reductionPasses
theorem unforgeable_quantum : UnforgeableQuantum := quantum_of (steps Solve.reduced) reductionPasses
theorem unforgeable_under : UnforgeableUnder := under_of (steps Solve.reduced) reductionPasses
theorem secret : Secret := secret_of (steps Solve.reduced) reductionPasses
theorem secret_quantum : SecretQuantum := secretQuantum_of (steps Solve.reduced) reductionPasses
theorem secret_under : SecretUnder := secretUnder_of (steps Solve.reduced) reductionPasses
theorem secret_by_finder : SecretQuantumByFinder := byFinder_of (steps Solve.reduced) reductionPasses
theorem borne : Borne := RealKem.borne
theorem one_key_calls : OneKeyCalls := oneKeyCalls
theorem counted : Counted := RealKem.counted
theorem solver_counted : SolverCounted := solverCounted
theorem pointwise : Pointwise := RealKem.pointwise
end MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Main
