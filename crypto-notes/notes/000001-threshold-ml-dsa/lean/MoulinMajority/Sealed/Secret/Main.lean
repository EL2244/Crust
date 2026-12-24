import MoulinMajority.Sealed.Proof.Secret
import MoulinMajority.Sealed.Secret.Falls
/-! # The theorems on keys and shares under the sealed layer -/
namespace MoulinMajority.Sealed
theorem secret : Secret := secret_holds
theorem secret_quantum : SecretQuantum := secretQuantum
theorem secret_counted : SecretCounted := secretCounted
theorem secret_pointwise : SecretPointwise := secretPointwise
theorem secret_borne : SecretBorne := secretBorne
theorem secret_light : SecretLight := secretLight
theorem secret_can_fall : SecretCanFall := canFall
end MoulinMajority.Sealed
