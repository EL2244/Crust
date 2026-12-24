import Graupel.Proof.IdealKeygen.Resharing.Top
/-! # Graupel across resharing after the ideal key generation: the theorems -/
namespace Graupel.Reshare
theorem unforgeable_after_ideal_keygen : AfterKeygen.Unforgeable := AfterKeygen.unforgeable
theorem quantum_unforgeable_after_ideal_keygen : AfterKeygen.QuantumUnforgeable := AfterKeygen.quantumUnforgeable
theorem ideal_links_after_ideal_keygen : AfterKeygen.Ideal ∧ AfterKeygen.Shown ∧ AfterKeygen.IdealAnswered ∧ AfterKeygen.Linked :=
  AfterKeygen.idealLinks
theorem answered_after_ideal_keygen : AfterKeygen.Answered := AfterKeygen.answered
theorem costs_after_ideal_keygen : AfterKeygen.Solver.Costs := AfterKeygen.Solver.costs
theorem solvers_named_after_ideal_keygen : AfterKeygen.Solver.Named := AfterKeygen.Solver.named
theorem solvers_lifted_after_ideal_keygen : AfterKeygen.Solver.Lifted := AfterKeygen.Solver.lifted
theorem ideal_keygen_from_standard : AfterKeygen.Solver.FromStandard := AfterKeygen.fromStandard
theorem standard_solvers_after_ideal_keygen : AfterKeygen.Solver.StandardSolvers := AfterKeygen.Solver.standardSolvers
theorem ideal_keygen_from_cca : AfterKeygen.FromCca := AfterKeygen.fromCca
theorem key_rows_after_ideal_keygen : AfterKeygen.Rows := AfterKeygen.rows
end Graupel.Reshare
