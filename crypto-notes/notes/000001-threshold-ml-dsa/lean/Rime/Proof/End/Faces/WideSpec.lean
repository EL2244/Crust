import Rime.Proof.End.Faces.Spec
import Rime.Proof.ExpandA.Spec
open Rime.Bound
noncomputable section
namespace Rime.Wide
open Classical Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Bound
def EndRows : Prop :=
  (EachOpen fun ℓ W C' ld x => ∀ r, let w := Sess.work ℓ
    SecondEnd (Core.Single.frame ℓ W (Constants.leastM ℓ) x.tries) (planted (Open.signer ℓ W) C' ld r) (Sess.toTries C')
      (Core.Single.toIdeal ℓ W Bound.mark) mark stored (·.kept.cells) (·.1.Fits ld) (Bound.Cells ((ℓ.K + 5) * W.qC))
      (width (Open.setting ℓ W))
      (Wide.atop (Open.setting ℓ W) w 2 (2 * w + (2 ^ ℓ.n + 1) * ((ℓ.K + 1) * (32 * (x.tries + 1) + 5))))) ∧
  EachMasked fun ρ W C' ld x => ∀ r, let w := Share.work ρ
    SecondEnd (Core.Many.frame ρ W x.tries) (planted (Masked.signer ρ W) C' ld r) (Share.toSums C') (Core.Many.toIdeal C')
      mark stored (·.cells) (·.1.Fits ld) (Bound.Cells W.qC) (width (Masked.setting ρ W))
      (Wide.atop (Masked.setting ρ W) w 2 (2 * w + 3 * ((ρ.K + 1) * (32 * (x.tries + 1) + 5))))
end Rime.Wide
