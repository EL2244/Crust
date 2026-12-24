import Rime.Mldsa87.Proof.Game.AllOf
import Rime.Mldsa87.Proof.Game.End
import Rime.Mldsa87.Proof.Game.KeyMove
import Rime.Mldsa87.Proof.Game.SessAll
namespace Rime.Mldsa87.MaskedForm.Model
theorem same : Same := same_of Plan.opening' (Plan.every_of Plan.name Plan.start Plan.deliver Plan.recover' Plan.ack
  Plan.offer Plan.commit Plan.reveal Plan.sign) Plan.final'
theorem claims_of_rest (rare : Rare) (least : Least) : Claims := claims_of same rare least
end Rime.Mldsa87.MaskedForm.Model
