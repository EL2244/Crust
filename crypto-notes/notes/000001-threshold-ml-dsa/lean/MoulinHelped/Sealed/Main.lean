import MoulinHelped.Sealed.Proof.Joined
import MoulinHelped.Sealed.Proof.CoreTop
import MoulinHelped.Sealed.Proof.More
/-! # The theorems on the sealed layer of helped Moulin -/
namespace MoulinHelped.Sealed
theorem unforgeable : Unforgeable := classical_of (nine Core.toBooks)
theorem unforgeable_quantum : UnforgeableQuantum := quantum_from (nine Core.toBooks)
theorem counted : Counted := counted_holds
theorem few_hits : FewHits := fewHits
theorem few_forks_borne : Borne := borne
theorem forks_by_committee : ByCommittee := byCommittee
theorem one_call_for_a_call : Pointwise := pointwise
theorem light_forger : Light := light
end MoulinHelped.Sealed
