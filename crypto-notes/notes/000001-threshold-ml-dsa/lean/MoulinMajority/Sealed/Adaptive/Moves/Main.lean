import MoulinMajority.Sealed.Adaptive.Moves.Tables.Top
import MoulinMajority.Sealed.Adaptive.Moves.Tables.More
import MoulinMajority.Sealed.Adaptive.Moves.Proof.Joined
/-! # The theorems on the sealed game on bytes with key generation, resharing, a real KEM and parties that fall during the game -/
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
theorem process_unforgeable : Unforgeable := unforgeable_of allSteps
theorem process_secret : Secret := secret_of allSteps
theorem reduction_counted : Counted := counted_holds
theorem solver_calls : SolverCounted := solver_counted
theorem process_oracles_passed : OraclesPassed := oraclesPassed
theorem process_forks_borne : Borne := borne_holds
theorem to_process : Making.ToProcess := Making.toProcess
theorem relay_counts : Making.Relays := Making.relays
theorem bytes_unforgeable : Making.Unforgeable := Making.unforgeable_of to_process relay_counts process_unforgeable
theorem bytes_secret : Making.Secret := Making.secret_of to_process relay_counts process_secret
theorem bytes_oracles_passed : Making.OraclesPassed := Making.oraclesPassed
theorem bytes_forks_borne : Making.Borne := Making.borne
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves
