import MoulinMajority.Sealed.Adaptive.Keys.Proof.Joined
import MoulinMajority.Sealed.Adaptive.Keys.Proof.More
/-! # The theorems on key runs under the sealed layer, with parties that fall during the game and a real KEM -/
namespace MoulinMajority.Adaptive.Sealed.Keys
theorem unforgeable : Unforgeable := unforgeable_of allSteps
theorem secret : Secret := secret_of allSteps
theorem counted : Counted := counted_holds
theorem solver_calls : SolverCounted := solver_counted
theorem oracles_passed : OraclesPassed := oraclesPassed
theorem few_forks_borne : Borne := borne_holds
end MoulinMajority.Adaptive.Sealed.Keys
