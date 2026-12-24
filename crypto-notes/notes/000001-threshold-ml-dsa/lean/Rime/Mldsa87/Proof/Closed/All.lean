import Rime.Mldsa87.Masked.Proof.Bound.Wit
import Rime.Mldsa87.Masked.Proof.NumTop
import Rime.Mldsa87.Proof.Closed.Join
import Rime.Mldsa87.Proof.Game.All
namespace Rime.Mldsa87.MaskedForm.Model.Closed
theorem claims : Claim ∧ Figures :=
  ⟨claim_of Model.claims.2.2.1 Num.claims Bound.passes, figures⟩
end Rime.Mldsa87.MaskedForm.Model.Closed
