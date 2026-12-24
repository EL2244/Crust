import Sylvanite.Spec.Claims.Call
import Sylvanite.Spec.Traced.Says.Passwords
import Sylvanite.Spec.Traced.Passwords
/-! The calls of Proof/Leak/Passwords.lean under the claim ct. Written by tools/gen/claim_calls.py. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open sylvanite_pw sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak.Pw

noncomputable def calls : List Claim.Calls := [
  -- serve
  ⟨fun (i : Host × Cache × Table) => let p := i.1; let c := i.2.1; let t := i.2.2; Claim.Call.mk (X := p.Self × Slice (host.Named p.Secret) × c.Self × Array quota.Rate 2#usize × Slice U8 × Slice U8 × U64 × t.Self)
    (fun (h, k, ca, r, ten, msg, now, ta) => harden.serve p.inst c.inst t.inst h k ca r ten msg now ta)
    (fun (h, k, ca, r, ten, msg, now, ta) => (keys p k, ca, r, ten, msg, now, ta))
    (fun _ => ())
    (fun (h, k, ca, r, ten, msg, now, ta) => Of.sylvanite_pw.harden.serve.tr Of.shake.tr p.inst p.d c.inst c.d t.inst t.d h k ca r ten msg now ta)
    (fun (h, k, ca, r, ten, msg, now, ta) => Of.sylvanite_pw.harden.serve.sim Of.shake.tr Of.shake.sim p.inst p.d p.sd c.inst c.d c.sd t.inst t.d t.sd h k ca r ten msg now ta)
    (some fun (h, k, ca, r, ten, msg, now, ta) => Says.Pw.serve p h c t k ca r ten msg now ta)⟩,
  -- enrol
  ⟨fun (p : Host) => Claim.Call.mk (X := p.Self × harden.Web p.Key × Slice U8 × Slice U8 × Option Bytes)
    (fun (h, w, acc, pw, keep) => harden.enrol p.inst h w acc pw keep)
    (fun (h, w, acc, pw, keep) => (web p w, lenS acc, lenS pw, keep.map lenV))
    (fun r => okView (fun v => (lenV v.1, waiting p v.2.1, lenV v.2.2)) r.1)
    (fun (h, w, acc, pw, keep) => Of.sylvanite_pw.harden.enrol.tr Of.shake.tr p.inst p.d h w acc pw keep)
    (fun (h, w, acc, pw, keep) => Of.sylvanite_pw.harden.enrol.sim Of.shake.tr Of.shake.sim p.inst p.d p.sd h w acc pw keep)
    (some fun (h, w, acc, pw, keep) => Says.Pw.enrol p h w pw keep)⟩,
  -- rekey
  ⟨fun (p : Host) => Claim.Call.mk (X := p.Self × harden.Web p.Key × harden.Opened)
    (fun (h, w, o) => harden.rekey p.inst h w o)
    (fun (h, w, o) => (web p w, opened o))
    (fun r => okView (fun v => (lenV v.1, waiting p v.2.1, lenV v.2.2)) r.1)
    (fun (h, w, o) => Of.sylvanite_pw.harden.rekey.tr p.inst p.d h w o)
    (fun (h, w, o) => Of.sylvanite_pw.harden.rekey.sim p.inst p.d p.sd h w o)
    (some fun (h, w, o) => Says.Pw.rekey p h w o)⟩,
  -- verify
  ⟨fun (p : Host) => Claim.Call.mk (X := p.Self × harden.Web p.Key × Slice U8 × Slice U8 × Option (Slice U8))
    (fun (h, w, acc, pw, r) => harden.verify p.inst h w acc pw r)
    (fun (h, w, acc, pw, r) => (web p w, lenS acc, lenS pw, r))
    (fun r => okView (fun v => (lenV v.1, waiting p v.2.1, v.2.2)) r.1)
    (fun (h, w, acc, pw, r) => Of.sylvanite_pw.harden.verify.tr Of.shake.tr p.inst p.d h w acc pw r)
    (fun (h, w, acc, pw, r) => Of.sylvanite_pw.harden.verify.sim Of.shake.tr Of.shake.sim p.inst p.d p.sd h w acc pw r)
    (some fun (h, w, acc, pw, r) => Says.Pw.verify p h w acc pw r)⟩,
  -- enrolled
  ⟨fun (p : Host) => Claim.Call.mk (X := p.Self × harden.Waiting p.State × Slice U8 × Slice U8)
    (fun (h, w, s, resp) => harden.enrolled p.inst h w s resp)
    (fun (h, w, s, resp) => (waiting p w, lenS s, resp))
    (fun r => okView lenV r.1)
    (fun (h, w, s, resp) => Of.sylvanite_pw.harden.enrolled.tr Of.shake.tr p.inst p.d h w s resp)
    (fun (h, w, s, resp) => Of.sylvanite_pw.harden.enrolled.sim Of.shake.tr Of.shake.sim p.inst p.d p.sd h w s resp)
    (some fun (h, w, s, resp) => Says.Pw.finish p h w resp (Says.Pw.sealed p · w))⟩,
  -- verified
  ⟨fun (p : Host) => Claim.Call.mk (X := p.Self × harden.Waiting p.State × Bool × Slice U8)
    (fun (h, w, stale, resp) => harden.verified p.inst h w stale resp)
    (fun (h, w, stale, resp) => (waiting p w, stale, resp))
    (fun r => okView opened r.1)
    (fun (h, w, stale, resp) => Of.sylvanite_pw.harden.verified.tr Of.shake.tr p.inst p.d h w stale resp)
    (fun (h, w, stale, resp) => Of.sylvanite_pw.harden.verified.sim Of.shake.tr Of.shake.sim p.inst p.d p.sd h w stale resp)
    (some fun (h, w, stale, resp) => Says.Pw.finish p h w resp (Says.Pw.opened p · w))⟩]

end Sylvanite.Leak.Pw
