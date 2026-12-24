import Sylvanite.Spec.Claims.Call
import Sylvanite.Spec.Traced.Says.Tokens
import Sylvanite.Spec.Traced.TokensDesk
/-! The calls of Proof/Leak/TokensDesk.lean under the claim ct. Written by tools/gen/claim_calls.py. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open sylvanite_tokens sylvanite_core.Shipped Aeneas Aeneas.Std
namespace Sylvanite.Leak.Plain.Tokens
open Sylvanite.Leak.Tokens

noncomputable def callsDesk : List Claim.Calls := [
  -- desk_open
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × Array U8 32#usize × U8 × Bytes)
    (fun (c, k, op, s) => desk.open inst c k op s)
    (fun (c, k, op, s) => (c, op, s))
    (okView desk)
    (fun (c, k, op, s) => Of.sylvanite_tokens.desk.open.tr inst traces c k op s)
    (fun (c, k, op, s) => Of.sylvanite_tokens.desk.open.sim inst traces sims c k op s)
    (some fun (c, k, op, s) => Says.Tokens.deskOpen c op)⟩,
  -- desk_answers
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := desk.Desk Key State × U64 × Bool × Slice U8 × Slice U8 × Slice U8)
    (fun (d, st, r, u, n, s) => desk.answers d st r u n s)
    (fun (d, st, r, u, n, s) => (desk d, st, r, u, n, s))
    (id)
    (fun (d, st, r, u, n, s) => Of.sylvanite_tokens.desk.answers.tr d st r u n s)
    (fun (d, st, r, u, n, s) => Of.sylvanite_tokens.desk.answers.sim d st r u n s)
    (some fun (d, st, r, u, n, s) => [])⟩,
  -- desk_start
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := desk.Desk Key State × Slice U8 × U64)
    (fun (d, f, now) => desk.start inst d f now)
    (fun (d, f, now) => (desk d, f, now))
    (turn)
    (fun (d, f, now) => Of.sylvanite_tokens.desk.start.tr inst traces d f now)
    (fun (d, f, now) => Of.sylvanite_tokens.desk.start.sim inst traces sims d f now)
    (some fun (d, f, now) => Says.Tokens.deskStart d f now)⟩,
  -- desk_nonces
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Plan × directory.Entry × Usize × Option Bytes × U64)
    (fun (c, m, t, e, s, k, p, d, n, x, now) => desk.inner inst ⟨⟨c, m, .Nonces p d, t, e⟩, s, k, .Random n⟩ x now)
    (fun (c, m, t, e, s, k, p, d, n, x, now) => (c, m, t, engine e, s, k, plan p, d, n, x.map lenV, now))
    (turn)
    (fun (c, m, t, e, s, k, p, d, n, x, now) => Of.sylvanite_tokens.desk.inner.tr Of.shake.tr inst traces ⟨⟨c, m, .Nonces p d, t, e⟩, s, k, .Random n⟩ x now)
    (fun (c, m, t, e, s, k, p, d, n, x, now) => Of.sylvanite_tokens.desk.inner.sim Of.shake.tr Of.shake.sim inst traces sims ⟨⟨c, m, .Nonces p d, t, e⟩, s, k, .Random n⟩ x now)
    (some fun (c, m, t, e, s, k, p, d, n, x, now) => [])⟩,
  -- desk_blind
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Plan × directory.Entry × alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec Bytes × alloc.vec.Vec Bytes × Bytes × Option Bytes × U64)
    (fun (c, m, t, e, s, k, p, d, ns, rs, xs, i, x, now) => desk.inner inst ⟨⟨c, m, .Blind p d ns rs, t, e⟩, s, k, .Blind xs i⟩ x now)
    (fun (c, m, t, e, s, k, p, d, ns, rs, xs, i, x, now) => (c, m, t, engine e, s, k, plan p, d, lenV ns, lens rs, lens xs, i, x.map lenV, now))
    (turn)
    (fun (c, m, t, e, s, k, p, d, ns, rs, xs, i, x, now) => Of.sylvanite_tokens.desk.inner.tr Of.shake.tr inst traces ⟨⟨c, m, .Blind p d ns rs, t, e⟩, s, k, .Blind xs i⟩ x now)
    (fun (c, m, t, e, s, k, p, d, ns, rs, xs, i, x, now) => Of.sylvanite_tokens.desk.inner.sim Of.shake.tr Of.shake.sim inst traces sims ⟨⟨c, m, .Blind p d ns rs, t, e⟩, s, k, .Blind xs i⟩ x now)
    (some fun (c, m, t, e, s, k, p, d, ns, rs, xs, i, x, now) => x.elim [] (Says.Tokens.perform e (.Blind xs i)))⟩,
  -- desk_finalize
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Plan × directory.Entry × alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec (Array U8 num(digestBytes)#usize) × alloc.vec.Vec Bytes × Usize × Bytes × Option Bytes × U64)
    (fun (c, m, t, e, s, k, p, d, ns, ys, rs, i, r, x, now) => desk.inner inst ⟨⟨c, m, .Finalize p d ns ys rs i, t, e⟩, s, k, .Finalize r⟩ x now)
    (fun (c, m, t, e, s, k, p, d, ns, ys, rs, i, r, x, now) => (c, m, t, engine e, s, k, plan p, d, lenV ns, lenV ys, rs, i, r, x.map lenV, now))
    (turn)
    (fun (c, m, t, e, s, k, p, d, ns, ys, rs, i, r, x, now) => Of.sylvanite_tokens.desk.inner.tr Of.shake.tr inst traces ⟨⟨c, m, .Finalize p d ns ys rs i, t, e⟩, s, k, .Finalize r⟩ x now)
    (fun (c, m, t, e, s, k, p, d, ns, ys, rs, i, r, x, now) => Of.sylvanite_tokens.desk.inner.sim Of.shake.tr Of.shake.sim inst traces sims ⟨⟨c, m, .Finalize p d ns ys rs i, t, e⟩, s, k, .Finalize r⟩ x now)
    (some fun (c, m, t, e, s, k, p, d, ns, ys, rs, i, r, x, now) => x.elim [] (Says.Tokens.perform e (.Finalize r)))⟩,
  -- desk_key_check
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Plan × directory.Entry × Bytes × Bytes × Bytes × Option Bytes × U64)
    (fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => desk.inner inst ⟨⟨c, m, .KeyCheck p d l, t, e⟩, s, k, .Check y z⟩ x now)
    (fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => (c, m, t, engine e, s, k, plan p, d, l, lenV y, lenV z, x.map lenV, now))
    (turn)
    (fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => Of.sylvanite_tokens.desk.inner.tr Of.shake.tr inst traces ⟨⟨c, m, .KeyCheck p d l, t, e⟩, s, k, .Check y z⟩ x now)
    (fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => Of.sylvanite_tokens.desk.inner.sim Of.shake.tr Of.shake.sim inst traces sims ⟨⟨c, m, .KeyCheck p d l, t, e⟩, s, k, .Check y z⟩ x now)
    (some fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => x.elim [] (Says.Tokens.perform e (.Check y z)))⟩,
  -- desk_key_seal
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Plan × directory.Entry × Bytes × Bytes × Bytes × Option Bytes × U64)
    (fun (c, m, t, e, s, k, p, d, l, u, y, x, now) => desk.inner inst ⟨⟨c, m, .KeySeal p d l u, t, e⟩, s, k, .Seal y⟩ x now)
    (fun (c, m, t, e, s, k, p, d, l, u, y, x, now) => (c, m, t, engine e, s, k, plan p, d, l, u, lenV y, x.map lenV, now))
    (turn)
    (fun (c, m, t, e, s, k, p, d, l, u, y, x, now) => Of.sylvanite_tokens.desk.inner.tr Of.shake.tr inst traces ⟨⟨c, m, .KeySeal p d l u, t, e⟩, s, k, .Seal y⟩ x now)
    (fun (c, m, t, e, s, k, p, d, l, u, y, x, now) => Of.sylvanite_tokens.desk.inner.sim Of.shake.tr Of.shake.sim inst traces sims ⟨⟨c, m, .KeySeal p d l u, t, e⟩, s, k, .Seal y⟩ x now)
    (some fun (c, m, t, e, s, k, p, d, l, u, y, x, now) => [])⟩,
  -- desk_key_load
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Plan × directory.Entry × Bytes × Bytes × Bytes × Option Bytes × U64)
    (fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => desk.inner inst ⟨⟨c, m, .KeyOld p d l, t, e⟩, s, k, .Load y z⟩ x now)
    (fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => (c, m, t, engine e, s, k, plan p, d, l, y, z, x.map lenV, now))
    (turn)
    (fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => Of.sylvanite_tokens.desk.inner.tr Of.shake.tr inst traces ⟨⟨c, m, .KeyOld p d l, t, e⟩, s, k, .Load y z⟩ x now)
    (fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => Of.sylvanite_tokens.desk.inner.sim Of.shake.tr Of.shake.sim inst traces sims ⟨⟨c, m, .KeyOld p d l, t, e⟩, s, k, .Load y z⟩ x now)
    (some fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => x.elim [] (Says.Tokens.perform e (.Load y z)))⟩,
  -- desk_key_again
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Plan × directory.Entry × Bytes × Bytes × Bytes × Option Bytes × U64)
    (fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => desk.inner inst ⟨⟨c, m, .KeyOld p d l, t, e⟩, s, k, .Validate y z⟩ x now)
    (fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => (c, m, t, engine e, s, k, plan p, d, l, y, z, x.map lenV, now))
    (turn)
    (fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => Of.sylvanite_tokens.desk.inner.tr Of.shake.tr inst traces ⟨⟨c, m, .KeyOld p d l, t, e⟩, s, k, .Validate y z⟩ x now)
    (fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => Of.sylvanite_tokens.desk.inner.sim Of.shake.tr Of.shake.sim inst traces sims ⟨⟨c, m, .KeyOld p d l, t, e⟩, s, k, .Validate y z⟩ x now)
    (some fun (c, m, t, e, s, k, p, d, l, y, z, x, now) => x.elim [] (Says.Tokens.perform e (.Validate y z)))⟩,
  -- desk_key_new
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Plan × directory.Entry × Bytes × Bytes × Bytes × Bytes × Option Bytes × U64)
    (fun (c, m, t, e, s, k, p, d, l, u, y, z, x, now) => desk.inner inst ⟨⟨c, m, .KeyNew p d l u, t, e⟩, s, k, .Validate y z⟩ x now)
    (fun (c, m, t, e, s, k, p, d, l, u, y, z, x, now) => (c, m, t, engine e, s, k, plan p, d, l, u, y, z, x.map lenV, now))
    (turn)
    (fun (c, m, t, e, s, k, p, d, l, u, y, z, x, now) => Of.sylvanite_tokens.desk.inner.tr Of.shake.tr inst traces ⟨⟨c, m, .KeyNew p d l u, t, e⟩, s, k, .Validate y z⟩ x now)
    (fun (c, m, t, e, s, k, p, d, l, u, y, z, x, now) => Of.sylvanite_tokens.desk.inner.sim Of.shake.tr Of.shake.sim inst traces sims ⟨⟨c, m, .KeyNew p d l u, t, e⟩, s, k, .Validate y z⟩ x now)
    (some fun (c, m, t, e, s, k, p, d, l, u, y, z, x, now) => x.elim [] (Says.Tokens.perform e (.Validate y z)))⟩,
  -- desk_resume
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := desk.Desk Key State × machine.Event × U64)
    (fun (d, ev, now) => desk.resume inst d ev now)
    (fun (d, ev, now) => (desk d, ev, now))
    (turn)
    (fun (d, ev, now) => Of.sylvanite_tokens.desk.resume.tr inst traces d ev now)
    (fun (d, ev, now) => Of.sylvanite_tokens.desk.resume.sim inst traces sims d ev now)
    (some fun (d, ev, now) => Says.Tokens.deskResume d ev now)⟩,
  -- desk_take_read
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Action × machine.Plan × Bytes × U64)
    (fun (c, m, t, e, s, k, w, p, b, now) => desk.resume inst ⟨⟨c, m, .TakeRead p, t, e⟩, s, { k with stage := desk.PASS }, w⟩ (.Bytes b) now)
    (fun (c, m, t, e, s, k, w, p, b, now) => (c, m, t, engine e, s, k, waits w, plan p, lenV b, now))
    (turn)
    (fun (c, m, t, e, s, k, w, p, b, now) => Of.sylvanite_tokens.desk.resume.tr inst traces ⟨⟨c, m, .TakeRead p, t, e⟩, s, { k with stage := desk.PASS }, w⟩ (.Bytes b) now)
    (fun (c, m, t, e, s, k, w, p, b, now) => Of.sylvanite_tokens.desk.resume.sim inst traces sims ⟨⟨c, m, .TakeRead p, t, e⟩, s, { k with stage := desk.PASS }, w⟩ (.Bytes b) now)
    (some fun (c, m, t, e, s, k, w, p, b, now) => if k.last < now then [] else Says.Tokens.step c (.TakeRead p) (.Bytes b))⟩,
  -- desk_add_read
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Action × machine.Plan × alloc.vec.Vec record.Held × Bytes × U64)
    (fun (c, m, t, e, s, k, w, p, g, b, now) => desk.resume inst ⟨⟨c, m, .AddRead p g, t, e⟩, s, { k with stage := desk.PASS }, w⟩ (.Bytes b) now)
    (fun (c, m, t, e, s, k, w, p, g, b, now) => (c, m, t, engine e, s, k, waits w, plan p, mapV stored g, lenV b, now))
    (turn)
    (fun (c, m, t, e, s, k, w, p, g, b, now) => Of.sylvanite_tokens.desk.resume.tr inst traces ⟨⟨c, m, .AddRead p g, t, e⟩, s, { k with stage := desk.PASS }, w⟩ (.Bytes b) now)
    (fun (c, m, t, e, s, k, w, p, g, b, now) => Of.sylvanite_tokens.desk.resume.sim inst traces sims ⟨⟨c, m, .AddRead p g, t, e⟩, s, { k with stage := desk.PASS }, w⟩ (.Bytes b) now)
    (some fun (c, m, t, e, s, k, w, p, g, b, now) => if k.last < now then [] else Says.Tokens.step c (.AddRead p g) (.Bytes b))⟩,
  -- desk_forget_read
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × desk.Clerk × machine.Action × Bytes × U64)
    (fun (c, m, t, e, s, k, w, b, now) => desk.resume inst ⟨⟨c, m, .ForgetRead, t, e⟩, s, { k with stage := desk.PASS }, w⟩ (.Bytes b) now)
    (fun (c, m, t, e, s, k, w, b, now) => (c, m, t, engine e, s, k, waits w, lenV b, now))
    (turn)
    (fun (c, m, t, e, s, k, w, b, now) => Of.sylvanite_tokens.desk.resume.tr inst traces ⟨⟨c, m, .ForgetRead, t, e⟩, s, { k with stage := desk.PASS }, w⟩ (.Bytes b) now)
    (fun (c, m, t, e, s, k, w, b, now) => Of.sylvanite_tokens.desk.resume.sim inst traces sims ⟨⟨c, m, .ForgetRead, t, e⟩, s, { k with stage := desk.PASS }, w⟩ (.Bytes b) now)
    (some fun (c, m, t, e, s, k, w, b, now) => if k.last < now then [] else Says.Tokens.step c .ForgetRead (.Bytes b))⟩,
  -- ct_eq
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := Slice U8 × Slice U8)
    (fun (a, b) => bytes.ct_eq a b)
    (fun (a, b) => (lenS a, lenS b))
    (id)
    (fun (a, b) => Of.sylvanite_tokens.bytes.ct_eq.tr a b)
    (fun (a, b) => Of.sylvanite_tokens.bytes.ct_eq.sim a b)
    (some fun (a, b) => differ a.val b.val)⟩,
  -- token_input
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := message.Token)
    (fun t => message.token_input t)
    (fun t => (t.kind, t.key_id))
    (lenV)
    (fun t => Of.sylvanite_tokens.message.token_input.tr t)
    (fun t => Of.sylvanite_tokens.message.token_input.sim t)
    (some fun t => [])⟩,
  -- write_request
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := U16 × U8 × Slice U8 × Slice U8)
    (fun (k, i, b, x) => message.write_request k i b x)
    (fun (k, i, b, x) => (k, i, lenS b, x))
    (lenV)
    (fun (k, i, b, x) => Of.sylvanite_tokens.message.write_request.tr k i b x)
    (fun (k, i, b, x) => Of.sylvanite_tokens.message.write_request.sim k i b x)
    (some fun (k, i, b, x) => [])⟩]

end Sylvanite.Leak.Plain.Tokens
