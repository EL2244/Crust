import MoulinHelped.Adaptive.Main
import MoulinHelped.Adaptive.OnBytes.Proof.LinkAll
import MoulinHelped.Adaptive.OnBytes.Proof.RingSingle
import MoulinHelped.Adaptive.OnBytes.Proof.SolverCalls
import MoulinHelped.Adaptive.OnBytes.Proof.Top
/-! # The theorems for corruption during the game, on bytes -/
namespace MoulinHelped.Adaptive.OnBytes
theorem channels_ideal : ChannelsIdeal := Linking.linked
theorem reduced_counts : ReducedCounts := Linking.reducedCounts
theorem unforgeable : Unforgeable := unforgeable_of channels_ideal reduced_counts Adaptive.unforgeable
theorem secret : Secret := secret_of channels_ideal reduced_counts Adaptive.secret
theorem unforgeable_from_stock : UnforgeableFromStock := fromStock_of channels_ideal reduced_counts Adaptive.unforgeable_from_stock
theorem unforgeable_from_lattices : UnforgeableFromLattices := fromLattices_of channels_ideal reduced_counts Adaptive.unforgeable_from_lattices
theorem verdicts_outward : VerdictsOutward := outward
theorem kem_solver_calls : KemSolverCalls := @Linking.Solver.calls_of_counts Linking.counts
theorem one_challenge : OneChallenge := oneChallenge
theorem figure : Figure := figure_holds
end MoulinHelped.Adaptive.OnBytes
