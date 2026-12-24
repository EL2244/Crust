import Graupel.Proof.Tamper.Corollaries
/-! # The top theorems on Graupel after a tampered key generation

The statements are in Graupel/Statement/Tamper, and the witnesses in Graupel/Witness/Tamper. -/
namespace Graupel
theorem unforgeable_after_tampering : Tamper.Unforgeable := Tamper.classical_of Tamper.hops
theorem quantum_unforgeable_after_tampering : Tamper.QuantumUnforgeable := Tamper.quantum_of Tamper.hops
theorem costs_after_tampering : Tamper.Costs := Tamper.costs
theorem solvers_named_after_tampering : Tamper.Solver.Named := Tamper.Solver.named
theorem solvers_lifted_after_tampering : Tamper.Solver.Lifted := Tamper.Solver.lifted
theorem unforgeable_at_release_after_tampering : Tamper.Release.Unforgeable :=
  ⟨Tamper.Release.classical_of Tamper.Release.hops, Tamper.Release.quantum_of Tamper.Release.hops⟩
theorem unforgeable_in_clear_after_tampering : Tamper.Release.UnforgeableInClear := Tamper.Release.clear_of Tamper.Release.hops
theorem unforgeable_answered_after_tampering : Tamper.Release.UnforgeableAnswered := Tamper.Release.answered_of Tamper.Release.hops
theorem release_in_clear_after_tampering : Tamper.Release.InClear := Tamper.Release.inClear
theorem release_later_after_tampering : Tamper.Release.Later := Tamper.Release.later
theorem release_wider_after_tampering : Tamper.Release.Wider := Tamper.Release.wider
theorem release_readings_after_tampering : Tamper.Release.Readings := Tamper.Release.readings
theorem costs_at_release_after_tampering : Tamper.Release.Costs := Tamper.Release.costs
theorem solvers_named_at_release_after_tampering : Tamper.Release.Solver.Named := Tamper.Release.Solver.named
theorem solvers_lifted_at_release_after_tampering : Tamper.Release.Solver.Lifted := Tamper.Release.Solver.lifted
theorem tampering_from_standard : Tamper.FromStandard := Tamper.fromStandard
theorem standard_solvers_after_tampering : Tamper.StandardSolvers := Tamper.standardSolvers
end Graupel
