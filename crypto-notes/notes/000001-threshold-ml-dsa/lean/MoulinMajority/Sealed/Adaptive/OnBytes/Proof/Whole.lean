import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.Joined
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.More
/-! # The claims on the process with falls, for any formats -/
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Whole
theorem unforgeable : Unforgeable := classical_of allSteps
theorem unforgeable_quantum : UnforgeableQuantum := quantum_from allSteps
theorem unforgeable_under : UnforgeableUnder := under_of allSteps
theorem secret : Secret := secret_from allSteps
theorem secret_quantum : SecretQuantum := secretQuantum_from allSteps
theorem secret_under : SecretUnder := secretUnder_from allSteps
theorem counted : Counted := counted_holds
theorem each_level : Levels := levels
theorem oracles_passed : OraclesPassed := oraclesPassed
theorem few_forks_borne : Borne := borne
theorem light_solvers : Light := light
end MoulinMajority.Adaptive.Sealed.OnBytes.Whole
