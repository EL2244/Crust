import Rime.Estimates.Repair.Proof.Forgery.Repair
import Rime.Estimates.Repair.Proof.Forgery.SessAll
import Rime.Estimates.Repair.Proof.Forgery.Sim
namespace Rime.Estimates.Repair.Model
theorem same : Same := Plan.sim Plan.opening' (Plan.every_of Plan.name Plan.start Plan.deliver Plan.recover' Plan.ack
  (Plan.request_of Plan.room' Plan.logged) Plan.ask Plan.help Plan.restore Plan.reload) Plan.stays Plan.loses Plan.final'
end Rime.Estimates.Repair.Model
