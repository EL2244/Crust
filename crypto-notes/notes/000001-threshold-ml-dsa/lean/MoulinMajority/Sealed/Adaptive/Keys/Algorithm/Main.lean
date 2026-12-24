import MoulinMajority.Sealed.Adaptive.Keys.Algorithm.Proof
/-! # The theorems on the solvers for key runs under the sealed layer with falls -/
namespace MoulinMajority.Adaptive.Sealed.Keys
theorem same_program : SameProgram := Shape.same
theorem forger_is_algorithm : ForgerIsAlgorithm := Shape.forger
theorem solvers_are_algorithms : SolversAreAlgorithms := Shape.solvers
theorem forger_in_bound : ForgerInBound := Shape.forgerIn
theorem signer_in_bound : SignerInBound := Shape.signerIn
end MoulinMajority.Adaptive.Sealed.Keys
