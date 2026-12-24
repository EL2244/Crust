import Refine.MoulinSealedBound.Algorithm.Proof
import Refine.MoulinSealedBound.Proof.Batch
import Refine.MoulinSealedBound.Proof.Online
import Refine.MoulinSealedBound.Proof.Forks
import Refine.MoulinSealedBound.Proof.Says
import Refine.MoulinSealedBound.Proof.Top
import MoulinMajority.Sealed.OnBytes.Forks.Main
/-! # The theorems on the sealed game on the code -/
namespace Refine.MoulinSealedBound
theorem transfer : Transfer := (all_of onlinePart batch_holds).1
theorem same_words : Says := says_of onlinePart batch_holds
theorem forks_borne : Borne := borne_of onlinePart batch_holds MoulinMajority.Sealed.OnBytes.bytes_forks_borne
theorem forks_within : ForksWithin := within_of same_words
theorem unforgeable : Unforgeable := (all_of onlinePart batch_holds).2.1
theorem unforgeable_quantum : UnforgeableQuantum := (all_of onlinePart batch_holds).2.2.1
theorem secret : Secret := (all_of onlinePart batch_holds).2.2.2.1
theorem secret_quantum : SecretQuantum := (all_of onlinePart batch_holds).2.2.2.2
theorem forger_in_bound : ForgerInBound := Shape.forgerIn
theorem finder_in_bound : FinderInBound := Shape.finderIn
end Refine.MoulinSealedBound
