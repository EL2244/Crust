import Graupel.Adaptive.Quantum.Proof.After.All
import Graupel.Adaptive.Quantum.Proof.Seeded
/-! # The top theorems on Graupel under adaptive corruption, against calls in superposition -/
namespace Graupel.Adaptive
theorem quantum_unforgeable : QuantumUnforgeable := Falls.Steady.unforgeable
theorem quantum_unforgeable_at_last_message : QuantumUnforgeableAtLastMessage := Falls.Steady.atLastMessage
theorem quantum_unforgeable_at_release : QuantumUnforgeableAtRelease := Falls.Steady.atRelease
theorem quantum_unforgeable_in_clear : QuantumInClear := After.Steady.inClear
theorem quantum_unforgeable_after_tampering : After.QuantumAltered := After.Steady.altered
namespace After.Steady
theorem solvers_named : Solver.Names := Solver.names
theorem solvers_lifted : Solver.Lifted := Solver.lifted
theorem from_standard : FromStandard := fromStandard_of altered inClear
end After.Steady
namespace Steady
theorem solvers_named : Solver.Named := Solver.named
theorem solvers_lifted : Solver.Lifted := Solver.lifted
theorem from_standard : FromStandard :=
  fromStandard_of quantum_unforgeable quantum_unforgeable_at_last_message quantum_unforgeable_at_release
theorem seeded : Seeded := Falls.Steady.seeded
theorem seeded_lifted : SeededLifted := seededLifted
end Steady
end Graupel.Adaptive
