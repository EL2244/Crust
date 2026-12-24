import Refine.MoulinHelpedSealed.Algorithm.Proof
import Refine.MoulinHelpedSealed.Proof.Batch
import Refine.MoulinHelpedSealed.Proof.Online
import Refine.MoulinHelpedSealed.Proof.Forks
import Refine.MoulinHelpedSealed.Proof.Roles
import Refine.MoulinHelpedSealed.Proof.Says
import Refine.MoulinHelpedSealed.Proof.Top
import MoulinHelped.Sealed.OnBytes.Forks.Main
/-! # The theorems on the sealed game of helped Moulin on the code -/
namespace Refine.MoulinHelpedSealed
theorem transfer : Transfer := (all_of onlinePart batch_holds).1
theorem same_words : Says := says_of onlinePart batch_holds
theorem one_role : OneRole := oneRole
theorem forks_borne : Borne := borne_of onlinePart batch_holds MoulinHelped.Sealed.OnBytes.bytes_forks_borne
theorem forks_within : ForksWithin := within_of same_words
theorem unforgeable : Unforgeable := (all_of onlinePart batch_holds).2.1
theorem unforgeable_quantum : UnforgeableQuantum := (all_of onlinePart batch_holds).2.2.1
theorem secret : Secret := (all_of onlinePart batch_holds).2.2.2.1
theorem secret_quantum : SecretQuantum := (all_of onlinePart batch_holds).2.2.2.2
theorem secret_quantum_by_finder : SecretQuantumByFinder := byFinder_of transfer
theorem forger_in_bound : ForgerInBound := Shape.forgerIn
theorem finder_in_bound : FinderInBound := Shape.finderIn
end Refine.MoulinHelpedSealed
