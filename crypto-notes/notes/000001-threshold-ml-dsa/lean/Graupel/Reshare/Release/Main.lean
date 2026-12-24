import Graupel.Proof.Resharing.Release.Reading
/-! # The top theorems on Graupel across resharing at a true release -/
noncomputable section
namespace Graupel.Reshare
open Classical Finset Function Common Common.Threshold
theorem unforgeable_at_release : Release.Unforgeable := Release.unforgeable
theorem quantum_unforgeable_at_release : Release.QuantumUnforgeable := Release.quantumUnforgeable
theorem costs_at_release : Release.Solver.Costs := Release.Solver.costs
theorem solvers_named_at_release : Release.Solver.Named := Release.Solver.named
theorem solvers_lifted_at_release : Release.Solver.Lifted := Release.Solver.lifted
theorem from_standard_at_release : Release.Solver.FromStandard := Release.Solver.fromStandard
theorem standard_solvers_at_release : Release.Solver.StandardSolvers := Release.Solver.standardSolvers
theorem release_in_clear : Release.InClear := Release.inClear
theorem unforgeable_in_clear : Release.ClearBounds := Release.clearBounds
theorem release_from_cca : Release.FromCca := Release.fromCca
theorem key_rows_at_release : Release.Rows := Release.rows
theorem release_later : Release.Later := Release.later
theorem release_reads : Release.Reads := Release.reads
theorem release_decrypts : Release.Decrypts := Release.decrypts
theorem release_noted : Release.Noted := Release.adds
theorem release_in_play : Release.InPlay := Release.inPlay
end Graupel.Reshare
