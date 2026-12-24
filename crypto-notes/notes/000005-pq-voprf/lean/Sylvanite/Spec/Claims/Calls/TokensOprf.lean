import Sylvanite.Spec.Claims.Call
import Sylvanite.Spec.Traced.Says.Tokens
import Sylvanite.Spec.Traced.TokensOprf
/-! The calls of Proof/Leak/TokensOprf.lean under the claim ct. Written by tools/gen/claim_calls.py. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open sylvanite_tokens sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak.Plain.Tokens
open Sylvanite.Leak.Tokens

noncomputable def callsOprf : List Claim.Calls := [
  -- answer
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := Slice Secret × issuer.Plan)
    (fun (k, p) => serve.answer inst k p)
    (fun (k, p) => (mapS secret k, p))
    (fun r => (r.1, lenV r.2))
    (fun (k, p) => Of.sylvanite_tokens.serve.answer.tr inst traces k p)
    (fun (k, p) => Of.sylvanite_tokens.serve.answer.sim inst traces sims k p)
    (some fun (k, p) => Says.Tokens.answer k p)⟩,
  -- admits
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := origin.Origin × Slice Eval × Slice U8 × U64)
    (fun (o, k, f, now) => serve.admit inst o k f now)
    (fun (o, k, f, now) => (origin o, mapS eval k, f, now))
    (okView claim)
    (fun (o, k, f, now) => Of.sylvanite_tokens.serve.admit.tr Of.shake.tr inst traces o k f now)
    (fun (o, k, f, now) => Of.sylvanite_tokens.serve.admit.sim Of.shake.tr Of.shake.sim inst traces sims o k f now)
    (some fun (o, k, f, now) => Says.Tokens.admits o k f now)⟩,
  -- new
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × Array U8 32#usize)
    (fun (c, s) => engine.new inst c s)
    (fun (c, s) => c)
    (okView client)
    (fun (c, s) => Of.sylvanite_tokens.engine.new.tr inst traces c s)
    (fun (c, s) => Of.sylvanite_tokens.engine.new.sim inst traces sims c s)
    (some fun (c, s) => Says.Tokens.new c)⟩,
  -- perform
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := engine.Engine Key State × machine.Action × Bytes)
    (fun (e, a, x) => engine.perform inst e a x)
    (fun (e, a, x) => (engine e, a, lenV x))
    (fun r => (event r.1, engine r.2))
    (fun (e, a, x) => Of.sylvanite_tokens.engine.perform.tr Of.shake.tr inst traces e a x)
    (fun (e, a, x) => Of.sylvanite_tokens.engine.perform.sim Of.shake.tr Of.shake.sim inst traces sims e a x)
    (some fun (e, a, x) => Says.Tokens.perform e a x)⟩,
  -- perform_blind
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := engine.Engine Key State × alloc.vec.Vec Bytes × Bytes × Bytes)
    (fun (e, xs, i, x) => engine.perform inst e (.Blind xs i) x)
    (fun (e, xs, i, x) => (engine e, lens xs, i, lenV x))
    (fun r => (event r.1, engine r.2))
    (fun (e, xs, i, x) => Of.sylvanite_tokens.engine.perform.tr Of.shake.tr inst traces e (.Blind xs i) x)
    (fun (e, xs, i, x) => Of.sylvanite_tokens.engine.perform.sim Of.shake.tr Of.shake.sim inst traces sims e (.Blind xs i) x)
    (some fun (e, xs, i, x) => Says.Tokens.perform e (.Blind xs i) x)⟩,
  -- inner_nonces
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × machine.Plan × directory.Entry × Usize × Option Bytes × U64)
    (fun (c, m, t, e, p, d, n, x, now) => engine.inner inst ⟨c, m, .Nonces p d, t, e⟩ (.Random n) x now)
    (fun (c, m, t, e, p, d, n, x, now) => (c, m, t, engine e, plan p, d, n, x.map lenV, now))
    (step)
    (fun (c, m, t, e, p, d, n, x, now) => Of.sylvanite_tokens.engine.inner.tr Of.shake.tr inst traces ⟨c, m, .Nonces p d, t, e⟩ (.Random n) x now)
    (fun (c, m, t, e, p, d, n, x, now) => Of.sylvanite_tokens.engine.inner.sim Of.shake.tr Of.shake.sim inst traces sims ⟨c, m, .Nonces p d, t, e⟩ (.Random n) x now)
    (some fun (c, m, t, e, p, d, n, x, now) => [])⟩,
  -- inner_blind
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × machine.Plan × directory.Entry × alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec Bytes × alloc.vec.Vec Bytes × Bytes × Option Bytes × U64)
    (fun (c, m, t, e, p, d, ns, rs, xs, i, x, now) => engine.inner inst ⟨c, m, .Blind p d ns rs, t, e⟩ (.Blind xs i) x now)
    (fun (c, m, t, e, p, d, ns, rs, xs, i, x, now) => (c, m, t, engine e, plan p, d, lenV ns, lens rs, lens xs, i, x.map lenV, now))
    (step)
    (fun (c, m, t, e, p, d, ns, rs, xs, i, x, now) => Of.sylvanite_tokens.engine.inner.tr Of.shake.tr inst traces ⟨c, m, .Blind p d ns rs, t, e⟩ (.Blind xs i) x now)
    (fun (c, m, t, e, p, d, ns, rs, xs, i, x, now) => Of.sylvanite_tokens.engine.inner.sim Of.shake.tr Of.shake.sim inst traces sims ⟨c, m, .Blind p d ns rs, t, e⟩ (.Blind xs i) x now)
    (some fun (c, m, t, e, p, d, ns, rs, xs, i, x, now) => x.elim [] (Says.Tokens.perform e (.Blind xs i)))⟩,
  -- inner_finalize
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × machine.Plan × directory.Entry × alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec (Array U8 num(digestBytes)#usize) × alloc.vec.Vec Bytes × Usize × Bytes × Option Bytes × U64)
    (fun (c, m, t, e, p, d, ns, ys, rs, i, r, x, now) => engine.inner inst ⟨c, m, .Finalize p d ns ys rs i, t, e⟩ (.Finalize r) x now)
    (fun (c, m, t, e, p, d, ns, ys, rs, i, r, x, now) => (c, m, t, engine e, plan p, d, lenV ns, lenV ys, rs, i, r, x.map lenV, now))
    (step)
    (fun (c, m, t, e, p, d, ns, ys, rs, i, r, x, now) => Of.sylvanite_tokens.engine.inner.tr Of.shake.tr inst traces ⟨c, m, .Finalize p d ns ys rs i, t, e⟩ (.Finalize r) x now)
    (fun (c, m, t, e, p, d, ns, ys, rs, i, r, x, now) => Of.sylvanite_tokens.engine.inner.sim Of.shake.tr Of.shake.sim inst traces sims ⟨c, m, .Finalize p d ns ys rs i, t, e⟩ (.Finalize r) x now)
    (some fun (c, m, t, e, p, d, ns, ys, rs, i, r, x, now) => x.elim [] (Says.Tokens.perform e (.Finalize r)))⟩,
  -- begin
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := engine.Client Key State × U8 × Slice U8 × Slice U8 × U64)
    (fun (c, op, f, o, now) => engine.begin c op f o now)
    (fun (c, op, f, o, now) => (client c, op, f, o, now))
    (step)
    (fun (c, op, f, o, now) => Of.sylvanite_tokens.engine.begin.tr c op f o now)
    (fun (c, op, f, o, now) => Of.sylvanite_tokens.engine.begin.sim c op f o now)
    (some fun (c, op, f, o, now) => Says.Tokens.begin c op f o now)⟩,
  -- perform_seal
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := engine.Engine Key State × Bytes × Bytes)
    (fun (e, x, k) => engine.perform inst e (.Seal x) k)
    (fun (e, x, k) => (engine e, lenV x, lenV k))
    (fun r => (event r.1, engine r.2))
    (fun (e, x, k) => Of.sylvanite_tokens.engine.perform.tr Of.shake.tr inst traces e (.Seal x) k)
    (fun (e, x, k) => Of.sylvanite_tokens.engine.perform.sim Of.shake.tr Of.shake.sim inst traces sims e (.Seal x) k)
    (some fun (e, x, k) => [])⟩,
  -- perform_check
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := engine.Engine Key State × Bytes × Bytes × Bytes)
    (fun (e, x, y, k) => engine.perform inst e (.Check x y) k)
    (fun (e, x, y, k) => (engine e, lenV x, lenV y, lenV k))
    (fun r => (r.1, engine r.2))
    (fun (e, x, y, k) => Of.sylvanite_tokens.engine.perform.tr Of.shake.tr inst traces e (.Check x y) k)
    (fun (e, x, y, k) => Of.sylvanite_tokens.engine.perform.sim Of.shake.tr Of.shake.sim inst traces sims e (.Check x y) k)
    (some fun (e, x, y, k) => Says.Tokens.check e.secret x.deref y.deref)⟩,
  -- inner_key_check
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × machine.Plan × directory.Entry × Bytes × Bytes × Bytes × Option Bytes × U64)
    (fun (c, m, t, e, p, d, l, x, y, k, now) => engine.inner inst ⟨c, m, .KeyCheck p d l, t, e⟩ (.Check x y) k now)
    (fun (c, m, t, e, p, d, l, x, y, k, now) => (c, m, t, engine e, plan p, d, l, lenV x, lenV y, k.map lenV, now))
    (step)
    (fun (c, m, t, e, p, d, l, x, y, k, now) => Of.sylvanite_tokens.engine.inner.tr Of.shake.tr inst traces ⟨c, m, .KeyCheck p d l, t, e⟩ (.Check x y) k now)
    (fun (c, m, t, e, p, d, l, x, y, k, now) => Of.sylvanite_tokens.engine.inner.sim Of.shake.tr Of.shake.sim inst traces sims ⟨c, m, .KeyCheck p d l, t, e⟩ (.Check x y) k now)
    (some fun (c, m, t, e, p, d, l, x, y, k, now) => k.elim [] (Says.Tokens.perform e (.Check x y)))⟩,
  -- inner_key_seal
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × machine.Plan × directory.Entry × Bytes × Bytes × Bytes × Option Bytes × U64)
    (fun (c, m, t, e, p, d, l, u, x, k, now) => engine.inner inst ⟨c, m, .KeySeal p d l u, t, e⟩ (.Seal x) k now)
    (fun (c, m, t, e, p, d, l, u, x, k, now) => (c, m, t, engine e, plan p, d, l, u, lenV x, k.map lenV, now))
    (step)
    (fun (c, m, t, e, p, d, l, u, x, k, now) => Of.sylvanite_tokens.engine.inner.tr Of.shake.tr inst traces ⟨c, m, .KeySeal p d l u, t, e⟩ (.Seal x) k now)
    (fun (c, m, t, e, p, d, l, u, x, k, now) => Of.sylvanite_tokens.engine.inner.sim Of.shake.tr Of.shake.sim inst traces sims ⟨c, m, .KeySeal p d l u, t, e⟩ (.Seal x) k now)
    (some fun (c, m, t, e, p, d, l, u, x, k, now) => [])⟩,
  -- resume
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := engine.Client Key State × machine.Event × U64)
    (fun (c, ev, now) => engine.resume c ev now)
    (fun (c, ev, now) => (client c, ev, now))
    (step)
    (fun (c, ev, now) => Of.sylvanite_tokens.engine.resume.tr c ev now)
    (fun (c, ev, now) => Of.sylvanite_tokens.engine.resume.sim c ev now)
    (some fun (c, ev, now) => Says.Tokens.resume c ev)⟩,
  -- resume_take_read
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × machine.Plan × Bytes × U64)
    (fun (c, m, t, e, p, b, now) => engine.resume ⟨c, m, .TakeRead p, t, e⟩ (.Bytes b) now)
    (fun (c, m, t, e, p, b, now) => (c, m, t, engine e, plan p, lenV b, now))
    (step)
    (fun (c, m, t, e, p, b, now) => Of.sylvanite_tokens.engine.resume.tr ⟨c, m, .TakeRead p, t, e⟩ (.Bytes b) now)
    (fun (c, m, t, e, p, b, now) => Of.sylvanite_tokens.engine.resume.sim ⟨c, m, .TakeRead p, t, e⟩ (.Bytes b) now)
    (some fun (c, m, t, e, p, b, now) => Says.Tokens.step c (.TakeRead p) (.Bytes b))⟩,
  -- resume_add_read
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × machine.Plan × alloc.vec.Vec record.Held × Bytes × U64)
    (fun (c, m, t, e, p, g, b, now) => engine.resume ⟨c, m, .AddRead p g, t, e⟩ (.Bytes b) now)
    (fun (c, m, t, e, p, g, b, now) => (c, m, t, engine e, plan p, mapV stored g, lenV b, now))
    (step)
    (fun (c, m, t, e, p, g, b, now) => Of.sylvanite_tokens.engine.resume.tr ⟨c, m, .AddRead p g, t, e⟩ (.Bytes b) now)
    (fun (c, m, t, e, p, g, b, now) => Of.sylvanite_tokens.engine.resume.sim ⟨c, m, .AddRead p g, t, e⟩ (.Bytes b) now)
    (some fun (c, m, t, e, p, g, b, now) => Says.Tokens.step c (.AddRead p g) (.Bytes b))⟩,
  -- resume_forget_read
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × U64 × engine.Engine Key State × Bytes × U64)
    (fun (c, m, t, e, b, now) => engine.resume ⟨c, m, .ForgetRead, t, e⟩ (.Bytes b) now)
    (fun (c, m, t, e, b, now) => (c, m, t, engine e, lenV b, now))
    (step)
    (fun (c, m, t, e, b, now) => Of.sylvanite_tokens.engine.resume.tr ⟨c, m, .ForgetRead, t, e⟩ (.Bytes b) now)
    (fun (c, m, t, e, b, now) => Of.sylvanite_tokens.engine.resume.sim ⟨c, m, .ForgetRead, t, e⟩ (.Bytes b) now)
    (some fun (c, m, t, e, b, now) => Says.Tokens.step c .ForgetRead (.Bytes b))⟩]

end Sylvanite.Leak.Plain.Tokens
