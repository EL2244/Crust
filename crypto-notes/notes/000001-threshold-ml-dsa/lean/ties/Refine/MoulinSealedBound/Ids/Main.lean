import Refine.MoulinSealedBound.Ids.Proof
/-! # The sealed game on the code, counted in identifiers: the theorems -/
namespace Refine.MoulinSealedBound.Ids
theorem unforgeable : Unforgeable := unforgeable_holds
theorem unforgeable_quantum : UnforgeableQuantum := unforgeableQuantum_holds
theorem secret : Secret := secret_holds
theorem secret_quantum : SecretQuantum := secretQuantum_holds
theorem roomy : Roomy := roomy_holds
end Refine.MoulinSealedBound.Ids
