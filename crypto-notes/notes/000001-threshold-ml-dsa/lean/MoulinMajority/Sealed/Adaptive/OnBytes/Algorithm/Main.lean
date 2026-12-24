import MoulinMajority.Sealed.Adaptive.OnBytes.Algorithm.Proof
import MoulinMajority.Sealed.Adaptive.OnBytes.Tables.Atoms
/-! # The theorems on the solvers for the sealed game on bytes with falls -/
namespace MoulinMajority.Adaptive.Sealed.OnBytes
theorem forger_is_algorithm : ForgerIsAlgorithm := Shape.forger
theorem solvers_are_algorithms : SolversAreAlgorithms := Shape.solvers
theorem forger_in_bound : ForgerInBound := Shape.forgerIn
theorem signer_in_bound : SignerInBound := Shape.signerIn
theorem inputs_apart : InputsApart := namesOne
end MoulinMajority.Adaptive.Sealed.OnBytes
