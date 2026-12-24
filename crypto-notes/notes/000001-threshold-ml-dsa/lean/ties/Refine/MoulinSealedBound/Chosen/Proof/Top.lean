import Refine.MoulinSealedBound.Chosen.Proof.Bounds
import Refine.MoulinSealedBound.Chosen.Proof.Wishes
/-! # All claims from the parts on the code and the claims on bytes -/
namespace Refine.MoulinSealedBound.Chosen
open MoulinMajority.Sealed.OnBytes.Chosen
theorem all_of (us : UsingPart) (mk : MakingPart) (f : Making.UnforgeableHere) (fq : Making.UnforgeableHereBy) (s : Making.Secret) (sq : Making.SecretBy) :
    Transfer ∧ Unforgeable ∧ UnforgeableQuantum ∧ Secret ∧ SecretQuantum :=
  have t := transfer_of wishes us mk
  ⟨t, unforgeable_of t f, unforgeableQuantum_of t fq, secret_of t s, secretQuantum_of t sq⟩
end Refine.MoulinSealedBound.Chosen
