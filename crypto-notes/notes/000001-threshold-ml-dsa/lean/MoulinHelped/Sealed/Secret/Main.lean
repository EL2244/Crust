import MoulinHelped.Sealed.Proof.Secret
import MoulinHelped.Sealed.Secret.Falls
/-! # The theorems on keys and shares under the sealed layer -/
namespace MoulinHelped.Sealed
theorem secret : Secret := secret_holds
theorem secret_quantum : SecretQuantum := secretQuantum
theorem secret_quantum_by_finder : SecretQuantumByFinder := byFinder
theorem secret_counted : SecretCounted := secretCounted
theorem secret_pointwise : SecretPointwise := secretPointwise
theorem secret_borne : SecretBorne := secretBorne
theorem borne_by_committee : BorneByCommittee := borneByCommittee
theorem secret_light : SecretLight := secretLight
theorem secret_can_fall : SecretCanFall := canFall
end MoulinHelped.Sealed
