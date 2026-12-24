import Rime.BoundSessions.Proof.Game.AllOf
import Rime.BoundSessions.Proof.Game.KeyMove
import Rime.BoundSessions.Proof.Game.SessAll
namespace Rime.BoundSessions.Model
theorem same : Same := same_of Plan.opening' (Plan.every_of Plan.name Plan.start Plan.deliver Plan.recover' Plan.ack
  Plan.request) Plan.final'
theorem claims_of_rest (H : Bounds) (rare : Rare) (least : Least) : Claims := claims_of H same rare least
end Rime.BoundSessions.Model
