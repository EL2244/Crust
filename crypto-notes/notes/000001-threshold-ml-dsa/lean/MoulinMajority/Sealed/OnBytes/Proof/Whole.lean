import MoulinMajority.Sealed.OnBytes.Proof.Joined
import MoulinMajority.Sealed.OnBytes.Proof.CoreTop
import MoulinMajority.Sealed.OnBytes.Proof.More
import MoulinMajority.Sealed.OnBytes.Proof.Secret
/-! # The claims on the process, for any formats -/
namespace MoulinMajority.Sealed.OnBytes.Whole
theorem unforgeable : Unforgeable := classical_of (eight Core.toBooks)
theorem unforgeable_quantum : UnforgeableQuantum := quantum_from (eight Core.toBooks)
theorem unforgeable_under : UnforgeableUnder := under_of (eight Core.toBooks)
theorem counted : Counted := counted_holds
theorem few_hits : FewHits := fewHits
theorem few_forks_borne : Borne := borne
theorem one_call_for_a_call : Pointwise := pointwise
theorem light_forger : Light := light
theorem secret : Secret := secret_holds
theorem secret_quantum : SecretQuantum := secretQuantum
theorem secret_under : SecretUnder := secretUnder
theorem secret_counted : SecretCounted := secretCounted
theorem secret_pointwise : SecretPointwise := secretPointwise
theorem secret_borne : SecretBorne := secretBorne
theorem secret_light : SecretLight := secretLight
end MoulinMajority.Sealed.OnBytes.Whole
