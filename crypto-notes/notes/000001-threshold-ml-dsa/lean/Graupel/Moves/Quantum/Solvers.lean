import Graupel.Moves.Quantum.Proof.SolveTop
/-! # The top theorems on the quantum solvers across resharing -/
namespace Graupel.Reshare.Moves.Steady
theorem solvers_named : Solver.Names := Solve.names
theorem solvers_lifted : Solver.Lifted := Solve.lifted
theorem solvers_coded : Solver.Coded := Solve.coded
end Graupel.Reshare.Moves.Steady
