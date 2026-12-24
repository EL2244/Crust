import MoulinMajority.Sealed.Adaptive.Moves.Algorithm.Proof
/-! # The theorems on the solvers for the sealed game on bytes with key runs and falls -/
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
theorem same_program : SameProgram := Shape.same
theorem forger_is_algorithm : ForgerIsAlgorithm := Shape.forger
theorem solvers_are_algorithms : SolversAreAlgorithms := Shape.solvers
theorem forger_in_bound : ForgerInBound := Shape.forgerIn
theorem signer_in_bound : SignerInBound := Shape.signerIn
theorem inputs_apart : InputsApart := Shape.inputsApart
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
