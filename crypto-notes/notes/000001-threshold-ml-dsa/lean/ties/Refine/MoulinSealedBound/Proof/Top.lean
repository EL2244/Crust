import Refine.MoulinSealedBound.Proof.Bounds
import MoulinMajority.Sealed.OnBytes.Main
/-! # All claims from the claims on batches and on online phases -/
namespace Refine.MoulinSealedBound
open MoulinMajority.Sealed.OnBytes
theorem all_of (online : OnlinePart) (batch : BatchPart) : Transfer ∧ Unforgeable ∧ UnforgeableQuantum ∧ Secret ∧ SecretQuantum :=
  have t := transfer_of online batch
  ⟨t, unforgeable_of t bytes_unforgeable, unforgeableQuantum_of t bytes_unforgeable_by, secret_of t bytes_secret, secretQuantum_of t bytes_secret_by⟩
end Refine.MoulinSealedBound
