import Sylvanite.Spec.Claims.Call
import Sylvanite.Spec.Traced.Says.Passwords
import Sylvanite.Spec.Traced.PasswordsLimit
/-! The calls of Proof/Leak/PasswordsLimit.lean under the claim ct. Written by tools/gen/claim_calls.py. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open sylvanite_pw sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak.Pw

noncomputable def callsLimit : List Claim.Calls := [
  -- limit_enrolled
  ⟨fun (i : Host × Ledger) => let p := i.1; let g := i.2; Claim.Call.mk (X := p.Self × limit.Limit g.Self × harden.Waiting p.State × Slice U8 × Slice U8)
    (fun (h, l, w, s, resp) => limit.enrolled p.inst g.inst h l w s resp)
    (fun (h, l, w, s, resp) => (l, waiting p w, lenS s, resp))
    (fun _ => ())
    (fun (h, l, w, s, resp) => Of.sylvanite_pw.limit.enrolled.tr Of.shake.tr p.inst p.d g.inst g.d h l w s resp)
    (fun (h, l, w, s, resp) => Of.sylvanite_pw.limit.enrolled.sim Of.shake.tr Of.shake.sim p.inst p.d p.sd g.inst g.d g.sd h l w s resp)
    (some fun (h, l, w, s, resp) => Says.Pw.limited p h w resp (Says.Pw.sealed p · w) g l)⟩,
  -- limit_verified
  ⟨fun (i : Host × Ledger) => let p := i.1; let g := i.2; Claim.Call.mk (X := p.Self × limit.Limit g.Self × harden.Waiting p.State × Bool × Slice U8)
    (fun (h, l, w, stale, resp) => limit.verified p.inst g.inst h l w stale resp)
    (fun (h, l, w, stale, resp) => (l, waiting p w, stale, resp))
    (fun _ => ())
    (fun (h, l, w, stale, resp) => Of.sylvanite_pw.limit.verified.tr Of.shake.tr p.inst p.d g.inst g.d h l w stale resp)
    (fun (h, l, w, stale, resp) => Of.sylvanite_pw.limit.verified.sim Of.shake.tr Of.shake.sim p.inst p.d p.sd g.inst g.d g.sd h l w stale resp)
    (some fun (h, l, w, stale, resp) => Says.Pw.limited p h w resp (Says.Pw.opened p · w) g l)⟩]

end Sylvanite.Leak.Pw
