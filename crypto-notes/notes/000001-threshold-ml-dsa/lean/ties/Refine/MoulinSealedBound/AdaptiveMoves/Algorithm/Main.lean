import Refine.MoulinSealedBound.AdaptiveMoves.Algorithm.Proof
import MoulinMajority.Sealed.Adaptive.Moves.Algorithm.Main
/-! # The theorems on the solvers around an attacker on the code with key runs and falls -/
namespace Refine.MoulinSealedBound.AdaptiveMoves
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves
theorem forger_in_bound : ForgerInBound := forgerIn_of Making.forger_in_bound
theorem signer_in_bound : SignerInBound := signerIn_of Making.signer_in_bound
end Refine.MoulinSealedBound.AdaptiveMoves
