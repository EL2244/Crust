import MoulinMajority.Sealed.Keys.Proof.Joined
import MoulinMajority.Sealed.Keys.Proof.CoreTop
import MoulinMajority.Sealed.Keys.Proof.More
import MoulinMajority.LateNames.Main
/-! # The theorems on key runs under the sealed layer -/
namespace MoulinMajority.Sealed.Keys
theorem to_late : ToLate := toLate_of (nine Core.toBooks)
theorem to_late_quantum : ToLateQuantum := toLateQuantum_of (nine Core.toBooks)
theorem unforgeable : Unforgeable := unforgeable_of to_late LateNames.unforgeable
theorem unforgeable_quantum : UnforgeableQuantum := quantum_of to_late_quantum LateNames.simulated
theorem counted : Counted := counted_holds
theorem pointwise : Pointwise := pointwise_holds
theorem borne : Borne := borne_holds
end MoulinMajority.Sealed.Keys
