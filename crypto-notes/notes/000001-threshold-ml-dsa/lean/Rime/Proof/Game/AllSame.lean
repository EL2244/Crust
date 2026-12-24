import Rime.Proof.Game.AllOf
import Rime.Proof.Game.End
import Rime.Proof.Game.KeyMove
import Rime.Proof.Game.SessAll
namespace Rime.Model
theorem same : Same := same_of Plan.opening' (Plan.every_of Plan.name Plan.start Plan.deliver Plan.recover' Plan.ack
  Plan.offer Plan.commit Plan.reveal Plan.sign) Plan.final'
theorem claims_of_rest (rare : Rare) (least : Least) : Claims := claims_of same rare least
end Rime.Model
