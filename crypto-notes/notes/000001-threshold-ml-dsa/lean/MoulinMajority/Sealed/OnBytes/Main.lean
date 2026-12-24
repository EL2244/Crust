import MoulinMajority.Sealed.OnBytes.Tables.Top
import MoulinMajority.Sealed.OnBytes.Proof.Whole
/-! # The theorems on the sealed game on bytes -/
namespace MoulinMajority.Sealed.OnBytes
theorem to_process : ToProcess := toProcess
theorem relay_counts : Relays := relays
theorem bytes_unforgeable : BytesUnforgeable := unforgeable_of toProcess relays Whole.unforgeable
theorem bytes_unforgeable_by : BytesUnforgeableBy := unforgeableBy_of toProcess relays Whole.unforgeable_under
theorem bytes_unforgeable_quantum : BytesUnforgeableQuantum := quantum_of bytes_unforgeable_by
theorem bytes_secret : BytesSecret := secret_of toProcess relays Whole.secret
theorem bytes_secret_by : BytesSecretBy := secretBy_of toProcess relays Whole.secret_under
theorem bytes_secret_quantum : BytesSecretQuantum := secretQuantum_of bytes_secret_by
theorem reduction_counted : Counted := Whole.counted
theorem reduction_pointwise : Pointwise := Whole.one_call_for_a_call
theorem secret_counted : SecretCounted := Whole.secret_counted
theorem secret_pointwise : SecretPointwise := Whole.secret_pointwise
theorem few_hits : FewHits := Whole.few_hits
theorem few_forks_borne : Borne := Whole.few_forks_borne
theorem secret_borne : SecretBorne := Whole.secret_borne
theorem light_forger : Light := Whole.light_forger
theorem secret_light : SecretLight := Whole.secret_light
end MoulinMajority.Sealed.OnBytes
