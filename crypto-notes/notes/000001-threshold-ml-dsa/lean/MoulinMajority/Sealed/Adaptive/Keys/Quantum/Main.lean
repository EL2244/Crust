import MoulinMajority.Sealed.Adaptive.Keys.Quantum.Proof.Top
import MoulinMajority.Sealed.Adaptive.Keys.Proof.Joined
/-! # The theorems for key runs under the sealed layer with falls, against quantum queries -/
namespace MoulinMajority.Adaptive.Sealed.Keys.Superposed
theorem unforgeable : UnforgeableQuantum := unforgeable_of allSteps
theorem secret : SecretQuantum := secret_of allSteps
theorem player_counts : PlayerCounts := playerCounts
theorem solver_calls : SolverCalls := solverCalls
end MoulinMajority.Adaptive.Sealed.Keys.Superposed
