import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Bounds
/-! # All claims from the parts on the code and the claims on bytes -/
namespace Refine.MoulinHelpedSealed.ChosenMoves
open MoulinHelped.Sealed.OnBytes.ChosenMoves
theorem all_of (t : Transfer) (f : Making.Unforgeable) (fq : Making.UnforgeableBy) (s : Making.Secret) (sq : Making.SecretBy) :
    Unforgeable ∧ UnforgeableQuantum ∧ Secret ∧ SecretQuantum :=
  ⟨unforgeable_of t f, unforgeableQuantum_of t fq, secret_of t s, secretQuantum_of t sq⟩
end Refine.MoulinHelpedSealed.ChosenMoves
