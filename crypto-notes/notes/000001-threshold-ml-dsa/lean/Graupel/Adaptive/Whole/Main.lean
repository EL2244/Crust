import Graupel.Adaptive.Whole.Proof.NumAll
import Graupel.Adaptive.Whole.Proof.Solvers
/-! # The top theorems on Graupel with a dealer under adaptive corruption -/
namespace Graupel.Adaptive
theorem unforgeable : Unforgeable := Falls.unforgeable
theorem unforgeable_at_last_message : UnforgeableAtLastMessage := Falls.atLastMessage
theorem unforgeable_at_release : UnforgeableAtRelease := Falls.atRelease
theorem solver_costs : Costs := Falls.costs
theorem solvers_named : Solver.Named := Solver.named
end Graupel.Adaptive
