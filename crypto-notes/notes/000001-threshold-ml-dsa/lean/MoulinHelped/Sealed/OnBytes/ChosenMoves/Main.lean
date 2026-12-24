import MoulinHelped.Sealed.OnBytes.ChosenMoves.Tables.Top
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Main
/-! # The theorems on the sealed game of helped Moulin on bytes with chosen keys and resharing -/
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
theorem to_process : ToProcess := toProcess
theorem relay_counts : Relays := relays
theorem one_committee : OneCommittee := oneCommittee
theorem unforgeable : Unforgeable := unforgeable_of toProcess relays RealKem.Main.unforgeable
theorem unforgeable_by : UnforgeableBy := unforgeableBy_of toProcess relays RealKem.Main.unforgeable_under
theorem unforgeable_quantum : UnforgeableQuantum := quantum_of unforgeable_by
theorem secret : Secret := secret_of toProcess relays RealKem.Main.secret
theorem secret_by : SecretBy := secretBy_of toProcess relays RealKem.Main.secret_under
theorem secret_quantum : SecretQuantum := secretQuantum_of secret_by
theorem secret_by_finder : SecretByFinder := secretByFinder_of toProcess relays RealKem.Main.secret_by_finder_under
theorem secret_quantum_by_finder : SecretQuantumByFinder := fun G T K n d h M S A s e c f caps p =>
  secret_by_finder G T K n d h M S _ s e c f ((Common.Hop.tools.meets _ _ _ _ Common.Threshold.Move.isOracle).2 A n d h caps)
    ((Common.Hop.back.2.1 _ _ _ _ Common.Threshold.Move.isOracle).2 A n d h caps) p
theorem reduction_counted : RealKem.Counted := RealKem.Main.counted
theorem solvers_counted : RealKem.SolverCounted := RealKem.Main.solver_counted
theorem one_call_for_a_call : RealKem.Pointwise := RealKem.Main.pointwise
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
