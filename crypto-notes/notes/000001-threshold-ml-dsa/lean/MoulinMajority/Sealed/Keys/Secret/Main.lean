import MoulinMajority.Sealed.Keys.Secret.Falls
/-! # The theorems on keys and shares for key runs under the sealed layer -/
namespace MoulinMajority.Sealed.Keys
theorem secret : Secret := secret_holds
theorem secret_quantum : SecretQuantum := secretQuantum
theorem secret_quantum_by_finder : SecretQuantumByFinder := byFinder
theorem secret_counted : SecretCounted := secretCounted
theorem secret_pointwise : SecretPointwise := secretPointwise
theorem secret_borne : SecretBorne := secretBorne
theorem secret_light : SecretLight := secretLight
theorem stored_is_kept : StoredIsKept := storedIsKept
theorem floors : Floors := floors_hold
theorem key_falls : KeyFalls := keyFalls
theorem shares_fall : SharesFall := sharesFall
end MoulinMajority.Sealed.Keys
