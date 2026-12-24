import Graupel.Proof.Challengers
import Graupel.Proof.IdealKeygen.Answered
import Graupel.Proof.IdealKeygen.Corollaries
import Graupel.Proof.IdealKeygen.Seeds
/-! # Graupel after the ideal key generation: the theorems -/
namespace Graupel
theorem unforgeable_after_ideal_keygen : IdealKeygen.Unforgeable := IdealKeygen.unforgeable
theorem quantum_unforgeable_after_ideal_keygen : IdealKeygen.QuantumUnforgeable := IdealKeygen.quantumUnforgeable
theorem random_functions_after_ideal_keygen : IdealKeygen.Random := IdealKeygen.random
theorem tied_seeds_after_ideal_keygen : IdealKeygen.Reseeds := IdealKeygen.reseeds
theorem answered_after_ideal_keygen : IdealKeygen.Answered := IdealKeygen.answered
theorem costs_after_ideal_keygen : IdealKeygen.Costs := IdealKeygen.costs
theorem solvers_named_after_ideal_keygen : IdealKeygen.Solver.Named := IdealKeygen.Solver.named
theorem solvers_lifted_after_ideal_keygen : IdealKeygen.Solver.Lifted ∧ IdealKeygen.Solver.Hosts :=
  ⟨IdealKeygen.Solver.lifted, fun _ => ⟨Solver.hosted fun z => z.elim, Solver.hosted fun z => z.elim⟩⟩
theorem ideal_keygen_from_standard : IdealKeygen.FromStandard := IdealKeygen.fromStandard
theorem standard_solvers_after_ideal_keygen : IdealKeygen.StandardSolvers := IdealKeygen.standardSolvers
end Graupel
