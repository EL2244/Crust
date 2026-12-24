import MoulinMajority.Sealed.Adaptive.Moves.Quantum.Proof.Top
import MoulinMajority.Sealed.Adaptive.Moves.Proof.Joined
import MoulinMajority.Sealed.Adaptive.Moves.Tables.Top
/-! # The theorems for key runs on bytes under the sealed layer with falls, against quantum queries -/
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Superposed
theorem unforgeable : UnforgeableQuantum := unforgeable_of allSteps toProcess relays
theorem secret : SecretQuantum := secret_of allSteps toProcess relays
theorem player_counts : PlayerCounts := playerCounts relays
theorem solver_calls : SolverCalls := solverCalls relays
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Superposed
