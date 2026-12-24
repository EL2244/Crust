import Refine.MoulinHelpedSealed.Keys.Algorithm.Proof
import Refine.MoulinHelpedSealed.Keys.Proof.Roles
import Refine.MoulinHelpedSealed.Keys.Proof.Whole
import MoulinHelped.Sealed.OnBytes.Keys.Main
/-! # The theorems on the sealed game of helped Moulin on the code, with key generation -/
namespace Refine.MoulinHelpedSealed.Keys
open MoulinHelped.Sealed.OnBytes.Keys
theorem transfer : Transfer := transfer_holds
theorem same_words : Says := says_of wishes using_holds making_holds
theorem forks_borne : Borne := borne_of wishes using_holds making_holds
theorem one_role : OneRole := role_of wishes using_holds making_holds
theorem lift_counts : Lifts := lifts
theorem unforgeable : Unforgeable := unforgeable_of transfer_holds Making.unforgeable
theorem unforgeable_quantum : UnforgeableQuantum := unforgeableQuantum_of transfer_holds Making.unforgeable_by
theorem secret : Secret := secret_of transfer_holds Making.secret
theorem secret_quantum : SecretQuantum := secretQuantum_of transfer_holds Making.secret_by
theorem secret_quantum_by_finder : SecretQuantumByFinder := Shape.byFinder transfer_holds Making.secret_by_finder
theorem forger_in_bound : ForgerInBound := Shape.forgerIn
theorem finder_in_bound : FinderInBound := Shape.finderIn
theorem solvers_in_bound : SolversInBound := Shape.solversIn
theorem solvers_under_each_code : SolversUnderEachCode := Shape.solversEvery
theorem solvers_send : SolversSend := Shape.sending
theorem are_algorithms : AreAlgorithms := Shape.algorithms
theorem unforgeable_by_circuits : UnforgeableByCircuits := Shape.unforgeableBy unforgeable_quantum
theorem secret_by_circuits : SecretByCircuits := Shape.secretBy secret_quantum
end Refine.MoulinHelpedSealed.Keys
