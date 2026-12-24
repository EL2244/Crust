import MoulinHelped.Sealed.Keys.Proof.Joined
import MoulinHelped.Sealed.Keys.Proof.CoreTop
import MoulinHelped.Sealed.Keys.Proof.More
import MoulinHelped.LateNames.Main
/-! # The theorems on key runs of helped Moulin under the sealed layer -/
namespace MoulinHelped.Sealed.Keys
theorem to_late : ToLate := toLate_of (ten Core.toBooks)
theorem to_late_quantum : ToLateQuantum := toLateQuantum_of (ten Core.toBooks)
theorem unforgeable : Unforgeable := unforgeable_of to_late LateNames.unforgeable
theorem unforgeable_quantum : UnforgeableQuantum := quantum_of to_late_quantum LateNames.simulated
theorem counted : Counted := counted_holds
theorem pointwise : Pointwise := pointwise_holds
theorem borne : Borne := borne_holds
end MoulinHelped.Sealed.Keys
