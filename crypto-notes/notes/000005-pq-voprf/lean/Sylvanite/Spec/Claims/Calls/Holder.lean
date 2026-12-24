import Sylvanite.Spec.Claims.Call
import Sylvanite.Spec.Traced.Says.Bridge
import Sylvanite.Spec.Traced.Holder
/-! The calls of Proof/Leak/Holder.lean under the claim ct. Written by tools/gen/claim_calls.py. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open sylvanite_bridge sylvanite_core sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak.Plain.Holder

noncomputable def callsHolder : List Claim.Calls := [
  -- begin
  ⟨fun (p : Rand) => Claim.Call.mk (X := H × Option (alloc.vec.Vec U8) × holder.Call × p.Self)
    (fun (h, b, c, r) => holder.begin inst p.inst h b c r)
    (fun (h, b, c, r) => (held h, b, call c))
    (fun r => (turn r.1, held r.2.1))
    (fun (h, b, c, r) => Of.sylvanite_bridge.holder.begin.tr inst traces p.inst p.d h b c r)
    (fun (h, b, c, r) => Of.sylvanite_bridge.holder.begin.sim inst traces sims p.inst p.d p.sd h b c r)
    (some fun (h, b, c, r) => Says.Bridge.begin p r h b c)⟩,
  -- resume
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := H × Bool)
    (fun (h, s) => holder.resume inst h s)
    (fun (h, s) => (held h, s))
    (fun r => (turn r.1, held r.2))
    (fun (h, s) => Of.sylvanite_bridge.holder.resume.tr inst traces h s)
    (fun (h, s) => Of.sylvanite_bridge.holder.resume.sim inst traces sims h s)
    (some fun (h, s) => Says.Bridge.resume h s)⟩]

end Sylvanite.Leak.Plain.Holder
