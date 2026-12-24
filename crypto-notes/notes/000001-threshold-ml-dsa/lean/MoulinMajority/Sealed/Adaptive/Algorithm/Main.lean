import MoulinMajority.Sealed.Adaptive.Algorithm.Proof
/-! # The theorems on the solvers for the sealed layer with falls -/
namespace MoulinMajority.Adaptive.Sealed
theorem forger_is_algorithm : ForgerIsAlgorithm := Shape.forger
theorem solvers_are_algorithms : SolversAreAlgorithms := Shape.solvers
theorem forger_in_bound : ForgerInBound := Shape.forgerIn
theorem signer_in_bound : SignerInBound := Shape.signerIn
end MoulinMajority.Adaptive.Sealed
