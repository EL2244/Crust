import Sylvanite.Spec.Claims.Call
import Sylvanite.Spec.Traced.Says.Passwords
import Sylvanite.Spec.Traced.PasswordsPorter
/-! The calls of Proof/Leak/PasswordsPorter.lean under the claim ct. Written by tools/gen/claim_calls.py. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open sylvanite_pw sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak.Pw

noncomputable def callsPorter : List Claim.Calls := [
  -- porter_begin
  ⟨fun (i : Host × Ledger × Files) => let p := i.1; let g := i.2.1; let r := i.2.2; Claim.Call.mk (X := p.Self × harden.Web p.Key × limit.Limit g.Self × r.Self × porter.Visit)
    (fun (h, w, l, s, v) => porter.begin p.inst g.inst r.inst h w l s v)
    (fun (h, w, l, s, v) => (web p w, l, s, caller v))
    (fun _ => ())
    (fun (h, w, l, s, v) => Of.sylvanite_pw.porter.begin.tr Of.shake.tr p.inst p.d g.inst g.d r.inst r.d h w l s v)
    (fun (h, w, l, s, v) => Of.sylvanite_pw.porter.begin.sim Of.shake.tr Of.shake.sim p.inst p.d p.sd g.inst g.d g.sd r.inst r.d r.sd h w l s v)
    (some fun (h, w, l, s, v) => Says.Pw.begin p h g l r s w v)⟩,
  -- porter_renew
  ⟨fun (i : Host × Ledger) => let p := i.1; let g := i.2; Claim.Call.mk (X := p.Self × harden.Web p.Key × limit.Limit g.Self × porter.Renewal)
    (fun (h, w, l, n) => porter.renew p.inst g.inst h w l n)
    (fun (h, w, l, n) => (web p w, l, renewal n))
    (fun _ => ())
    (fun (h, w, l, n) => Of.sylvanite_pw.porter.renew.tr Of.shake.tr p.inst p.d g.inst g.d h w l n)
    (fun (h, w, l, n) => Of.sylvanite_pw.porter.renew.sim Of.shake.tr Of.shake.sim p.inst p.d p.sd g.inst g.d g.sd h w l n)
    (some fun (h, w, l, n) => Says.Pw.renew p h g l w n)⟩,
  -- porter_resume
  ⟨fun (i : Host × Ledger × Files) => let p := i.1; let g := i.2.1; let r := i.2.2; Claim.Call.mk (X := p.Self × limit.Limit g.Self × r.Self × porter.Errand p.State × Res Bytes)
    (fun (h, l, s, e, a) => porter.resume p.inst g.inst r.inst h l s e a)
    (fun (h, l, s, e, a) => (l, s, chore p e, a))
    (fun _ => ())
    (fun (h, l, s, e, a) => Of.sylvanite_pw.porter.resume.tr Of.shake.tr p.inst p.d g.inst g.d r.inst r.d h l s e a)
    (fun (h, l, s, e, a) => Of.sylvanite_pw.porter.resume.sim Of.shake.tr Of.shake.sim p.inst p.d p.sd g.inst g.d g.sd r.inst r.d r.sd h l s e a)
    (some fun (h, l, s, e, a) => Says.Pw.resume p h g l r s e a)⟩,
  -- porter_local
  ⟨fun (i : Host × Drawer) => let p := i.1; let k := i.2; Claim.Call.mk (X := p.Self × k.Self)
    (fun (h, c) => porter.local p.inst k.inst h c)
    (fun (h, c) => (c.1, c.2.map lenV))
    (fun _ => ())
    (fun (h, c) => Of.sylvanite_pw.porter.local.tr p.inst p.d k.inst k.d h c)
    (fun (h, c) => Of.sylvanite_pw.porter.local.sim p.inst p.d p.sd k.inst k.d k.sd h c)
    (some fun (h, c) => Says.Pw.«local» p h k c)⟩]

end Sylvanite.Leak.Pw
