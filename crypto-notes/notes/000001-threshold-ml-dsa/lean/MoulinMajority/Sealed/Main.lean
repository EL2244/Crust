import MoulinMajority.Sealed.Proof.Joined
import MoulinMajority.Sealed.Proof.CoreTop
import MoulinMajority.Sealed.Proof.More
/-! # The theorems on the sealed layer -/
namespace MoulinMajority.Sealed
theorem unforgeable : Unforgeable := classical_of (eight Core.toBooks)
theorem unforgeable_quantum : UnforgeableQuantum := quantum_from (eight Core.toBooks)
theorem counted : Counted := counted_holds
theorem few_hits : FewHits := fewHits
theorem few_forks_borne : Borne := borne
theorem one_call_for_a_call : Pointwise := pointwise
theorem light_forger : Light := light
end MoulinMajority.Sealed
