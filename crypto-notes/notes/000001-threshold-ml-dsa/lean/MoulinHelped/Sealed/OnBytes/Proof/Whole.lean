import MoulinHelped.Sealed.OnBytes.Proof.Joined
import MoulinHelped.Sealed.OnBytes.Proof.CoreTop
import MoulinHelped.Sealed.OnBytes.Proof.More
import MoulinHelped.Sealed.OnBytes.Proof.Secret
/-! # The claims on the process, for any formats -/
namespace MoulinHelped.Sealed.OnBytes.Whole
theorem unforgeable : Unforgeable := classical_of (nine Core.toBooks)
theorem unforgeable_quantum : UnforgeableQuantum := quantum_from (nine Core.toBooks)
theorem unforgeable_under : UnforgeableUnder := under_of (nine Core.toBooks)
theorem counted : Counted := counted_holds
theorem few_hits : FewHits := fewHits
theorem few_forks_borne : Borne := borne
theorem forks_by_committee : ByCommittee := byCommittee
theorem borne_by_committee : BorneByCommittee := borneByCommittee
theorem one_call_for_a_call : Pointwise := pointwise
theorem light_forger : Light := light
theorem secret : Secret := secret_holds
theorem secret_quantum : SecretQuantum := secretQuantum
theorem secret_under : SecretUnder := secretUnder
theorem secret_quantum_by_finder : SecretQuantumByFinder := byFinder
theorem secret_under_by_finder : SecretUnderByFinder := underByFinder
theorem secret_counted : SecretCounted := secretCounted
theorem secret_pointwise : SecretPointwise := secretPointwise
theorem secret_borne : SecretBorne := secretBorne
theorem secret_light : SecretLight := secretLight
end MoulinHelped.Sealed.OnBytes.Whole
