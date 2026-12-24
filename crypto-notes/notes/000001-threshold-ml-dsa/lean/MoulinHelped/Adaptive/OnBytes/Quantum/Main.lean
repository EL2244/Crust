import MoulinHelped.Adaptive.OnBytes.Main
import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.Calls
/-! # The theorems for corruption during the game, on bytes, against quantum queries -/
namespace MoulinHelped.Adaptive.OnBytes.Superposed
theorem channels_ideal : ChannelsIdeal := channels_of Linking.steps ringedQ
theorem unforgeable : Unforgeable := unforgeable_of channels_ideal Adaptive.simulation Linking.reducedGains
theorem secret : Secret := secret_of channels_ideal Adaptive.simulation Linking.reducedGains
theorem player_counts : PlayerCounts := counts_of (lifted_of upperShape) boxed
theorem solver_calls : SolverCalls := solverCalls
theorem oracles_passed : OraclesPassed := oraclesPassed
theorem void_region : Void := void_holds
theorem figure : Figure := figure_holds
end MoulinHelped.Adaptive.OnBytes.Superposed
