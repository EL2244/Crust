import Refine.MoulinHelpedSealed.Keys.Proof.Bounds
import Refine.MoulinHelpedSealed.Keys.Proof.Wishes
/-! # All claims from the parts on the code and the claims on bytes -/
namespace Refine.MoulinHelpedSealed.Keys
open MoulinHelped.Sealed.OnBytes.Keys
theorem all_of (us : UsingPart) (mk : MakingPart) (f : Making.Unforgeable) (fq : Making.UnforgeableBy) (s : Making.Secret) (sq : Making.SecretBy) :
    Transfer ∧ Unforgeable ∧ UnforgeableQuantum ∧ Secret ∧ SecretQuantum :=
  have t := transfer_of wishes us mk
  ⟨t, unforgeable_of t f, unforgeableQuantum_of t fq, secret_of t s, secretQuantum_of t sq⟩
end Refine.MoulinHelpedSealed.Keys
