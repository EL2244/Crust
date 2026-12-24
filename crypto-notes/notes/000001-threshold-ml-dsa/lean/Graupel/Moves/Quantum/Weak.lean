import Graupel.Moves.Quantum.Proof.WeakSolve
import Graupel.Moves.Quantum.Proof.WeakTop
/-! # The top theorems across resharing against calls in superposition, with the step on capsules by weak tests -/
namespace Graupel.Reshare.Moves.Steady.Weak
theorem unforgeable_after_tampering : Altered := both.1
theorem unforgeable_after_ideal_keygen : AfterIdeal := both.2
theorem from_standard : FromStandard := Solve.fromStandard_of both.1 both.2
theorem solvers_named : Names := Solve.names
theorem solvers_lifted : Lifted := Solve.lifted
end Graupel.Reshare.Moves.Steady.Weak
