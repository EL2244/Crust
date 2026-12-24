import Graupel.Adaptive.Keys.Proof.All
/-! # The top theorems on Graupel under adaptive corruption after influenced keys, and on the count in the clear -/
namespace Graupel.Adaptive
theorem unforgeable_in_clear : InClear := After.inClear
theorem unforgeable_after_tampering : After.Altered := After.altered
theorem unforgeable_after_ideal_keygen : After.AfterIdeal := After.afterIdeal
namespace After
theorem solver_costs : Costs := costs
theorem solvers_named : Solver.Names := Solver.names
theorem from_standard : FromStandard := fromStandard costs altered afterIdeal inClear
theorem standard_solvers : StandardSolvers := standardSolvers costs
end After
end Graupel.Adaptive
