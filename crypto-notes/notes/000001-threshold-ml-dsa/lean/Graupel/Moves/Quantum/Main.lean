import Graupel.Moves.Quantum.Proof.All
/-! # The top theorems on Graupel under adaptive corruption across resharing, against calls in superposition -/
namespace Graupel.Reshare.Moves
theorem quantum_unforgeable_after_tampering : Steady.Altered := Steady.both.1
theorem quantum_unforgeable_after_ideal_keygen : Steady.AfterIdeal := Steady.both.2
theorem Steady.from_standard : Steady.FromStandard := Steady.Solve.fromStandard_of Steady.both.1 Steady.both.2
end Graupel.Reshare.Moves
