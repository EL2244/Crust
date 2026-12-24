import MoulinMajority.Sealed.Adaptive.Proof.Joined
import MoulinMajority.Sealed.Adaptive.Proof.More
/-! # The theorems on the sealed layer, with parties that fall during the game -/
namespace MoulinMajority.Adaptive.Sealed
theorem unforgeable : Unforgeable := classical_of allSteps
theorem unforgeable_quantum : UnforgeableQuantum := quantum_from allSteps
theorem secret : Secret := secret_from allSteps
theorem secret_quantum : SecretQuantum := secretQuantum_from allSteps
theorem counted : Counted := counted_holds
theorem each_level : Levels := levels
theorem oracles_passed : OraclesPassed := oraclesPassed
theorem few_forks_borne : Borne := borne
theorem light_solvers : Light := light
end MoulinMajority.Adaptive.Sealed
