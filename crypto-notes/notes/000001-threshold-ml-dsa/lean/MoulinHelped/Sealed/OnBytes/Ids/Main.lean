import MoulinHelped.Sealed.OnBytes.Ids.Proof.Roomy
import MoulinHelped.Sealed.OnBytes.Ids.Proof.Top
/-! # The sealed game of helped Moulin on bytes, counted in identifiers: the theorems -/
namespace MoulinHelped.Sealed.OnBytes.Ids
theorem unforgeable : Unforgeable := unforgeable_holds
theorem secret : Secret := secret_holds
theorem unforgeable_by : UnforgeableBy := unforgeableBy_holds
theorem secret_by : SecretBy := secretBy_holds
theorem counted : Counted := counted_holds
theorem roomy : Roomy := roomy_holds
end MoulinHelped.Sealed.OnBytes.Ids
