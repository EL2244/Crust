import Graupel.Turns.Whole.Proof.Pass.All
import Graupel.Turns.Whole.Proof.Pass.Clear
import Graupel.Turns.Whole.Proof.Pass.Corollaries
import Graupel.Turns.Whole.Proof.Pass.Seeded
import Graupel.Turns.Whole.Proof.Pass.Streams
/-! # The top theorems on Graupel with tokens and by turns, counted at a pass

The statements are in Graupel/Turns/Whole/Statement/Pass. -/
namespace Graupel.Turns.Whole
theorem unless_barred_at_pass : Pass.UnlessBarred := Pass.unless_barred_of Pass.hops
theorem quantum_unless_barred_at_pass : Pass.QuantumUnlessBarred := Pass.quantum_unless_barred_of Pass.hops
theorem members_alone_at_pass : Pass.MembersAlone :=
  Pass.members_alone_of unless_barred_at_pass quantum_unless_barred_at_pass no_approvers
theorem unforgeable_at_pass : Pass.Unforgeable := Pass.unforgeable_of unless_barred_at_pass approvals
theorem pass_decrypts : Pass.Decrypts := Pass.decrypts
theorem pass_stays : Pass.Stays := fun _ F Z => ⟨fun _ _ _ _ _ => .start _, fun _ => Pass.stays F Z⟩
theorem pass_tied : Pass.Tied := Pass.tied
theorem pass_in_clear : Pass.InClear := Pass.inClear
theorem unforgeable_in_clear : Pass.ClearBounds := Pass.clearBounds unforgeable_at_pass members_alone_at_pass
theorem seeded_at_pass : Pass.Seeded := Pass.seeded_of unforgeable_at_pass members_alone_at_pass
theorem seeded_in_clear : Pass.SeededClear := Pass.seededClear_of unforgeable_in_clear
theorem solver_costs_at_pass : Pass.Costs := Pass.costs
theorem one_size_at_pass : Pass.OneSize := Pass.oneSize
theorem on_streams_at_pass : Pass.OnStreams := Pass.onStreams
theorem solvers_named_at_pass : Pass.Solver.Named := Pass.Solver.named
theorem solvers_lifted_at_pass : Pass.Solver.Lifted := Pass.Solver.lifted
theorem from_standard_at_pass : Pass.FromStandard := Pass.fromStandard_of unforgeable_at_pass members_alone_at_pass
theorem standard_solvers_at_pass : Pass.StandardSolvers := Pass.standardSolvers
end Graupel.Turns.Whole
