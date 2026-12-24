import Refine.MoulinSealedBound.AdaptiveMoves.Proof.Bounds
import Refine.MoulinSealedBound.AdaptiveMoves.Proof.Says
import Refine.MoulinSealedBound.AdaptiveMoves.Proof.Still
import Refine.MoulinSealedBound.AdaptiveMoves.Proof.Step
import Refine.MoulinSealedBound.AdaptiveMoves.Proof.Alone
import Refine.MoulinSealedBound.AdaptiveMoves.Proof.Started
import MoulinMajority.Sealed.Adaptive.Moves.Main
import MoulinMajority.Sealed.Adaptive.Moves.Quantum.Main
import MoulinMajority.Sealed.Adaptive.Moves.Same.Main
/-! # The theorems on the sealed game on the code, with key generation, resharing and machines that fall during the game -/
namespace Refine.MoulinSealedBound.AdaptiveMoves
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves
theorem transfer : Transfer := transfer_of (stepPart_of Same.sameStep alonePart startPart stillPart) stillPart
theorem same_words : Says := says_of (stepPart_of Same.sameStep alonePart startPart stillPart) stillPart
theorem stores_shown : Shown := shown_of (stepPart_of Same.sameStep alonePart startPart stillPart) stillPart
theorem forks_borne : AdaptiveMoves.Borne := borne_of (stepPart_of Same.sameStep alonePart startPart stillPart) stillPart bytes_forks_borne
theorem unforgeable : AdaptiveMoves.Unforgeable := unforgeable_of transfer forks_borne bytes_unforgeable
theorem secret : AdaptiveMoves.Secret := secret_of transfer forks_borne bytes_secret
theorem unforgeable_quantum : UnforgeableQuantum := unforgeableQuantum_of transfer forks_borne Making.Superposed.unforgeable
theorem secret_quantum : SecretQuantum := secretQuantum_of transfer forks_borne Making.Superposed.secret
end Refine.MoulinSealedBound.AdaptiveMoves
