import Graupel.Moves.Proof.All
/-! # The top theorems on Graupel under adaptive corruption across resharing -/
namespace Graupel.Reshare.Moves
theorem unforgeable_after_tampering : Altered := hops.altered
theorem unforgeable_after_ideal_keygen : AfterIdeal := hops.afterIdeal
theorem solver_costs : Costs := hops.costs
theorem solvers_named : Solver.Names := Solver.names
theorem from_standard : FromStandard := hops.fromStandard
theorem standard_solvers : StandardSolvers := hops.standardSolvers
end Graupel.Reshare.Moves
