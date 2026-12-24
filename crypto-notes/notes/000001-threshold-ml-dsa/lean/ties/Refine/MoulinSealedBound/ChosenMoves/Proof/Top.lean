import Refine.MoulinSealedBound.ChosenMoves.Proof.Bounds
/-! # All claims from the parts on the code and the claims on bytes -/
namespace Refine.MoulinSealedBound.ChosenMoves
open MoulinMajority.Sealed.OnBytes.ChosenMoves
theorem all_of (t : Transfer) (f : Making.UnforgeableHere) (fq : Making.UnforgeableHereBy) (s : Making.Secret) (sq : Making.SecretBy) :
    Unforgeable ∧ UnforgeableQuantum ∧ Secret ∧ SecretQuantum :=
  ⟨unforgeable_of t f, unforgeableQuantum_of t fq, secret_of t s, secretQuantum_of t sq⟩
end Refine.MoulinSealedBound.ChosenMoves
