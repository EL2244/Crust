import Graupel.Turns.Whole.Proof.Barred
import Graupel.Turns.Whole.Proof.CostsLifted
import Graupel.Turns.Whole.Proof.CostsWays
import Graupel.Turns.Whole.Proof.Join
import Graupel.Turns.Whole.Proof.MirAll
import Graupel.Turns.Whole.Proof.OneSize
import Graupel.Turns.Whole.Proof.Opening.Costs
import Graupel.Turns.Whole.Proof.Opening.Join
import Graupel.Turns.Whole.Proof.Opening.Later
import Graupel.Turns.Whole.Proof.Opening.MirrorAll
/-! # The top theorems on Graupel with tokens and by turns -/
namespace Graupel.Turns.Whole
theorem unless_barred : UnlessBarred := unless_barred_of (hops_of mirrors)
theorem quantum_unless_barred : QuantumUnlessBarred := quantum_unless_barred_of (hops_of mirrors)
theorem no_approvers : NoApprovers := noApprovers
theorem members_alone : MembersAlone := members_alone_of unless_barred quantum_unless_barred noApprovers
theorem approvals : Approvals := Barred.approvals
theorem unforgeable : Unforgeable := unforgeable_of unless_barred approvals
theorem unforgeable_at_opening : Opening.Unforgeable := Opening.unforgeable_of_mirrors Opening.mirrors
theorem opening_later : Opening.Later := Opening.later
theorem prf_costs : PrfCosts := prfCosts
theorem one_size : OneSize := oneSize
theorem solver_costs : Costs := costs
theorem solvers_named : Solver.Named := Solver.named
theorem solvers_lifted : Solver.Lifted := Solver.lifted
theorem pair_hosted : Solver.PairHosted := Solver.pairHosted
theorem solver_costs_at_opening : Opening.Costs := Opening.costs
theorem solvers_named_at_opening : Opening.Solver.Named := Opening.Solver.named
theorem solvers_lifted_at_opening : Opening.Solver.Lifted := Opening.Solver.lifted
end Graupel.Turns.Whole
