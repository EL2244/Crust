import Graupel.Proof.Release.Clear
import Graupel.Proof.Release.Main
/-! # The top theorems on Graupel at a true release

The statements are in Graupel/Statement/Release, and the controls in Graupel/Witness/Release. -/
namespace Graupel
theorem unforgeable_at_release : UnforgeableAtRelease := Release.unforgeable
theorem quantum_unforgeable_at_release : QuantumUnforgeableAtRelease := Release.quantumUnforgeable
theorem release_decrypts : Release.Decrypts := Release.decrypts
theorem release_tied : Release.Tied := Release.tied
theorem release_in_clear : Release.InClear := Release.inClear
theorem unforgeable_in_clear : Release.ClearBounds :=
  Release.clearBounds unforgeable_at_release quantum_unforgeable_at_release
theorem costs_at_release : Release.Costs := Release.costs
theorem solvers_named_at_release : Release.Solver.Named := Release.Solver.named
theorem solvers_lifted_at_release : Release.Solver.Lifted := Release.Solver.lifted
theorem release_from_standard : Release.FromStandard := Release.fromStandard
theorem standard_solvers_at_release : Release.StandardSolvers := Release.standardSolvers
end Graupel
