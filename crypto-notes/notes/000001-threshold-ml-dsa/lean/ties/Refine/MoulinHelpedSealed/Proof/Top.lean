import Refine.MoulinHelpedSealed.Proof.Bounds
import Refine.MoulinHelpedSealed.Algorithm.Statement
import MoulinHelped.Sealed.OnBytes.Main
/-! # All claims from the claims on batches and on online phases -/
namespace Refine.MoulinHelpedSealed
open MoulinHelped.Sealed.OnBytes
theorem all_of (online : OnlinePart) (batch : BatchPart) : Transfer ∧ Unforgeable ∧ UnforgeableQuantum ∧ Secret ∧ SecretQuantum :=
  have t := transfer_of online batch
  ⟨t, unforgeable_of t bytes_unforgeable, unforgeableQuantum_of t bytes_unforgeable_by, secret_of t bytes_secret, secretQuantum_of t bytes_secret_by⟩
theorem byFinder_of (t : Transfer) : MoulinHelpedSealed.SecretQuantumByFinder := fun G V N K r n₀ M₀ S₀ n d h M A hN hK f a m =>
  near_down (bytes_secret_by_finder G V N n₀ M₀ S₀ n d h M _ f hN.apart (lifted_gains m ((Common.Hop.meets _ _ _ _ Call.isOra).2 A n d h a)) (lifted_sends m))
    ((t G V N K r hN hK).2 _)
end Refine.MoulinHelpedSealed
