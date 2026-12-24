import MoulinMajority.Sealed.Keys.RealKem.Proof.Joined
import MoulinMajority.Sealed.Keys.RealKem.Proof.Reduced
import MoulinMajority.Sealed.Keys.RealKem.Proof.More
import MoulinMajority.Sealed.Keys.RealKem.Witness.Figures
import MoulinMajority.Sealed.Keys.RealKem.Witness.Signs
import MoulinMajority.Sealed.Keys.RealKem.Witness.Match
/-! # The theorems on key runs under the sealed layer with a KEM that all can run -/
namespace MoulinMajority.Sealed.Keys.RealKem.Main
theorem unforgeable : Unforgeable := unforgeable_of (steps Solve.reduced) reductionPasses
theorem unforgeable_quantum : UnforgeableQuantum := quantum_of (steps Solve.reduced) reductionPasses
theorem secret : Secret := secret_of (steps Solve.reduced) reductionPasses
theorem secret_quantum : SecretQuantum := secretQuantum_of (steps Solve.reduced) reductionPasses
theorem secret_by_finder : SecretQuantumByFinder := byFinder_of (steps Solve.reduced) reductionPasses
theorem borne : Borne := RealKem.borne
theorem one_key_calls : OneKeyCalls := oneKeyCalls
theorem counted : Counted := RealKem.counted
theorem solver_counted : SolverCounted := solverCounted
theorem pointwise : Pointwise := RealKem.pointwise
theorem figures : Figures := RealKem.figures
theorem parts : Parts := RealKem.parts
theorem summed : Summed := RealKem.summed
theorem to_standard : ToStandard := toStandard
theorem signs : Signs := Seen.Stand.signs
theorem keys_match : KeysMatch := keysMatch
end MoulinMajority.Sealed.Keys.RealKem.Main
