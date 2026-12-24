import Sylvanite.Spec.Traced.Holder
import Sylvanite.Proof.Leak.Bridge
import Sylvanite.Gen.Bridge.Holder
/-!
The client of code/bridge/src/holder.rs. Of inputs, outputs and requests only the lengths are public, and of keys
and sessions what the schemes' views show. The record, references, tags and job numbers are public.
-/
open sylvanite_bridge sylvanite_core sylvanite_core.Shipped Aeneas.Std
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
namespace Sylvanite.Leak.Plain.Holder
sim_theorem begin : ∀ (p : Rand), SimulatesTo (X := H × Option (alloc.vec.Vec U8) × holder.Call × p.Self)
  (fun (h, b, c, r) => (held h, b, call c))
  (fun r => (turn r.1, held r.2.1))
  (fun (h, b, c, r) => holder.begin inst p.inst h b c r)
  (fun (h, b, c, r) => Of.sylvanite_bridge.holder.begin.tr inst traces p.inst p.d h b c r)
  (fun (h, b, c, r) => Of.sylvanite_bridge.holder.begin.sim inst traces sims p.inst p.d p.sd h b c r)
sim_theorem resume : SimulatesTo (X := H × Bool)
  (fun (h, s) => (held h, s))
  (fun r => (turn r.1, held r.2))
  (fun (h, s) => holder.resume inst h s)
  (fun (h, s) => Of.sylvanite_bridge.holder.resume.tr inst traces h s)
  (fun (h, s) => Of.sylvanite_bridge.holder.resume.sim inst traces sims h s)
end Sylvanite.Leak.Plain.Holder
