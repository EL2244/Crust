import Refine.MoulinHelpedSealed.Ids.Proof
/-! # The sealed game of helped Moulin on the code, counted in identifiers: the theorems -/
namespace Refine.MoulinHelpedSealed.Ids
theorem unforgeable : Unforgeable := unforgeable_holds
theorem unforgeable_quantum : UnforgeableQuantum := unforgeableQuantum_holds
theorem voided : Voided := voided_holds
theorem voided_quantum : VoidedQuantum := voidedQuantum_holds
theorem secret : Secret := secret_holds
theorem secret_quantum : SecretQuantum := secretQuantum_holds
theorem plain : Plain := plain_holds
theorem plain_secret : PlainSecret := plainSecret_holds
theorem roomy : Roomy := roomy_holds
end Refine.MoulinHelpedSealed.Ids
