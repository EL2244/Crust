import Sylvanite.Spec.Traced.Tokens
import Meta.Fwd
import Sylvanite.Gen.Tokens.Accept
import Sylvanite.Gen.Tokens.Auth
import Sylvanite.Gen.Tokens.B64
import Sylvanite.Gen.Tokens.Bytes
import Sylvanite.Gen.Tokens.Directory
import Sylvanite.Gen.Tokens.Engine
import Sylvanite.Gen.Tokens.Serve
import Sylvanite.Gen.Tokens.Error
import Sylvanite.Gen.Tokens.Issuer
import Sylvanite.Gen.Tokens.Json
import Sylvanite.Gen.Tokens.Kind
import Sylvanite.Gen.Tokens.Lists
import Sylvanite.Gen.Tokens.Machine
import Sylvanite.Gen.Tokens.Mac
import Sylvanite.Gen.Tokens.Message
import Sylvanite.Gen.Tokens.Mirror
import Sylvanite.Gen.Tokens.Origin
import Sylvanite.Gen.Tokens.Record
import Sylvanite.Gen.Tokens.Sha256
import Sylvanite.Gen.Tokens.Spent
import Sylvanite.Gen.Tokens.Table
/-!
The token layer (code/tokens) with the library's SHAKE256. Secret: MAC keys, the origin's secret, and a client's
nonces and authenticators until it shows them (digests of challenges follow from the public settings). No claim is made for the keys of the hash tables.
-/
open sylvanite_tokens sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak.Tokens
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
sim_theorem mac : Simulates (X := Array U8 32#usize × Slice U8)
  (fun (k, m) => lenS m)
  (fun (k, m) => mac.mac k m)
  (fun (k, m) => Of.sylvanite_tokens.mac.mac.tr Of.shake.tr k m)
  (fun (k, m) => Of.sylvanite_tokens.mac.mac.sim Of.shake.tr Of.shake.sim k m)
sim_theorem check : SimulatesTo (X := Array U8 32#usize × Slice U8 × Slice U8)
  (fun (k, m, t) => (lenS m, lenS t))
  (id)
  (fun (k, m, t) => mac.check k m t)
  (fun (k, m, t) => Of.sylvanite_tokens.mac.check.tr Of.shake.tr k m t)
  (fun (k, m, t) => Of.sylvanite_tokens.mac.check.sim Of.shake.tr Of.shake.sim k m t)
sim_theorem sha256 : Simulates (X := Slice U8)
  (fun m => lenS m)
  (fun m => sha256.sha256 m)
  (fun m => Of.sylvanite_tokens.sha256.sha256.tr m)
  (fun m => Of.sylvanite_tokens.sha256.sha256.sim m)
sim_theorem encode : SimulatesTo (X := Slice U8)
  (fun m => lenS m)
  (lenV)
  (fun m => b64.encode m)
  (fun m => Of.sylvanite_tokens.b64.encode.tr m)
  (fun m => Of.sylvanite_tokens.b64.encode.sim m)
sim_theorem decode : SimulatesTo (X := Slice U8)
  (fun m => lenS m)
  (Option.map lenV)
  (fun m => b64.decode m)
  (fun m => Of.sylvanite_tokens.b64.decode.tr m)
  (fun m => Of.sylvanite_tokens.b64.decode.sim m)
sim_theorem offer : SimulatesTo (X := origin.Origin × U64)
  (fun (o, now) => (origin o, now))
  (okView fun _ => ())
  (fun (o, now) => origin.offer o now)
  (fun (o, now) => Of.sylvanite_tokens.origin.offer.tr Of.shake.tr o now)
  (fun (o, now) => Of.sylvanite_tokens.origin.offer.sim Of.shake.tr Of.shake.sim o now)
sim_theorem origin_check : SimulatesTo (X := origin.Origin × auth.Credential × U64)
  (fun (o, c, now) => (origin o, credential c, now))
  (okView claim)
  (fun (o, c, now) => origin.check o c now)
  (fun (o, c, now) => Of.sylvanite_tokens.origin.check.tr Of.shake.tr o c now)
  (fun (o, c, now) => Of.sylvanite_tokens.origin.check.sim Of.shake.tr Of.shake.sim o c now)
sim_theorem write_credential : SimulatesTo (X := auth.Credential)
  (fun c => credential c)
  (lenV)
  (fun c => auth.write_credential c)
  (fun c => Of.sylvanite_tokens.auth.write_credential.tr c)
  (fun c => Of.sylvanite_tokens.auth.write_credential.sim c)
sim_theorem write_wallet : SimulatesTo (X := record.Wallet)
  (fun w => (w.version, mapV stored w.held))
  (lenV)
  (fun w => record.write_wallet w)
  (fun w => Of.sylvanite_tokens.record.write_wallet.tr w)
  (fun w => Of.sylvanite_tokens.record.write_wallet.sim w)
sim_theorem read_wallet : SimulatesTo (X := Slice U8)
  (fun b => lenS b)
  (Option.map fun w => (w.version, mapV stored w.held))
  (fun b => record.read_wallet b)
  (fun b => Of.sylvanite_tokens.record.read_wallet.tr b)
  (fun b => Of.sylvanite_tokens.record.read_wallet.sim b)

/-! The steps of the client whose state or event holds a secret. All other steps have public arguments. -/
sim_theorem due_read : SimulatesTo (X := accept.Config × machine.Memory × machine.Plan × machine.Event)
  (fun (c, m, p, ev) => (c, m, plan p, ev))
  next
  (fun (c, m, p, ev) => machine.step c m (.DueRead p) ev)
  (fun (c, m, p, ev) => Of.sylvanite_tokens.machine.step.tr c m (.DueRead p) ev)
  (fun (c, m, p, ev) => Of.sylvanite_tokens.machine.step.sim c m (.DueRead p) ev)
sim_theorem listed : SimulatesTo (X := accept.Config × machine.Memory × machine.Plan × Bytes × Bytes × machine.Event)
  (fun (c, m, p, o, n, ev) => (c, m, plan p, o, n, ev))
  next
  (fun (c, m, p, o, n, ev) => machine.step c m (.List p o n) ev)
  (fun (c, m, p, o, n, ev) => Of.sylvanite_tokens.machine.step.tr c m (.List p o n) ev)
  (fun (c, m, p, o, n, ev) => Of.sylvanite_tokens.machine.step.sim c m (.List p o n) ev)
sim_theorem due_swap : SimulatesTo (X := accept.Config × machine.Memory × machine.Plan × machine.Event)
  (fun (c, m, p, ev) => (c, m, plan p, ev))
  next
  (fun (c, m, p, ev) => machine.step c m (.DueSwap p) ev)
  (fun (c, m, p, ev) => Of.sylvanite_tokens.machine.step.tr c m (.DueSwap p) ev)
  (fun (c, m, p, ev) => Of.sylvanite_tokens.machine.step.sim c m (.DueSwap p) ev)
sim_theorem take_read : SimulatesTo (X := accept.Config × machine.Memory × machine.Plan × Bytes)
  (fun (c, m, p, b) => (c, m, plan p, lenV b))
  next
  (fun (c, m, p, b) => machine.step c m (.TakeRead p) (.Bytes b))
  (fun (c, m, p, b) => Of.sylvanite_tokens.machine.step.tr c m (.TakeRead p) (.Bytes b))
  (fun (c, m, p, b) => Of.sylvanite_tokens.machine.step.sim c m (.TakeRead p) (.Bytes b))
sim_theorem take_swap : SimulatesTo (X := accept.Config × machine.Memory × record.Held × machine.Event)
  (fun (c, m, x, ev) => (c, m, stored x, ev))
  next
  (fun (c, m, x, ev) => machine.step c m (.TakeSwap x) ev)
  (fun (c, m, x, ev) => Of.sylvanite_tokens.machine.step.tr c m (.TakeSwap x) ev)
  (fun (c, m, x, ev) => Of.sylvanite_tokens.machine.step.sim c m (.TakeSwap x) ev)
sim_theorem key_read : SimulatesTo (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × machine.Event)
  (fun (c, m, p, e, ev) => (c, m, plan p, e, ev))
  next
  (fun (c, m, p, e, ev) => machine.step c m (.KeyRead p e) ev)
  (fun (c, m, p, e, ev) => Of.sylvanite_tokens.machine.step.tr c m (.KeyRead p e) ev)
  (fun (c, m, p, e, ev) => Of.sylvanite_tokens.machine.step.sim c m (.KeyRead p e) ev)
sim_theorem key_check : SimulatesTo (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × Bytes × machine.Event)
  (fun (c, m, p, e, o, ev) => (c, m, plan p, e, o, ev))
  next
  (fun (c, m, p, e, o, ev) => machine.step c m (.KeyCheck p e o) ev)
  (fun (c, m, p, e, o, ev) => Of.sylvanite_tokens.machine.step.tr c m (.KeyCheck p e o) ev)
  (fun (c, m, p, e, o, ev) => Of.sylvanite_tokens.machine.step.sim c m (.KeyCheck p e o) ev)
sim_theorem key_old : SimulatesTo (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × Bytes × machine.Event)
  (fun (c, m, p, e, o, ev) => (c, m, plan p, e, o, ev))
  next
  (fun (c, m, p, e, o, ev) => machine.step c m (.KeyOld p e o) ev)
  (fun (c, m, p, e, o, ev) => Of.sylvanite_tokens.machine.step.tr c m (.KeyOld p e o) ev)
  (fun (c, m, p, e, o, ev) => Of.sylvanite_tokens.machine.step.sim c m (.KeyOld p e o) ev)
sim_theorem key_get : SimulatesTo (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × Bytes × machine.Event)
  (fun (c, m, p, e, o, ev) => (c, m, plan p, e, o, ev))
  next
  (fun (c, m, p, e, o, ev) => machine.step c m (.KeyGet p e o) ev)
  (fun (c, m, p, e, o, ev) => Of.sylvanite_tokens.machine.step.tr c m (.KeyGet p e o) ev)
  (fun (c, m, p, e, o, ev) => Of.sylvanite_tokens.machine.step.sim c m (.KeyGet p e o) ev)
sim_theorem key_new : SimulatesTo (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × Bytes × Bytes × machine.Event)
  (fun (c, m, p, e, o, k, ev) => (c, m, plan p, e, o, k, ev))
  next
  (fun (c, m, p, e, o, k, ev) => machine.step c m (.KeyNew p e o k) ev)
  (fun (c, m, p, e, o, k, ev) => Of.sylvanite_tokens.machine.step.tr c m (.KeyNew p e o k) ev)
  (fun (c, m, p, e, o, k, ev) => Of.sylvanite_tokens.machine.step.sim c m (.KeyNew p e o k) ev)
sim_theorem key_seal : SimulatesTo (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × Bytes × Bytes × machine.Event)
  (fun (c, m, p, e, o, k, ev) => (c, m, plan p, e, o, k, ev))
  next
  (fun (c, m, p, e, o, k, ev) => machine.step c m (.KeySeal p e o k) ev)
  (fun (c, m, p, e, o, k, ev) => Of.sylvanite_tokens.machine.step.tr c m (.KeySeal p e o k) ev)
  (fun (c, m, p, e, o, k, ev) => Of.sylvanite_tokens.machine.step.sim c m (.KeySeal p e o k) ev)
sim_theorem key_swap : SimulatesTo (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × machine.Event)
  (fun (c, m, p, e, ev) => (c, m, plan p, e, ev))
  next
  (fun (c, m, p, e, ev) => machine.step c m (.KeySwap p e) ev)
  (fun (c, m, p, e, ev) => Of.sylvanite_tokens.machine.step.tr c m (.KeySwap p e) ev)
  (fun (c, m, p, e, ev) => Of.sylvanite_tokens.machine.step.sim c m (.KeySwap p e) ev)
sim_theorem begin_read : SimulatesTo (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × U8 × machine.Event)
  (fun (c, m, p, e, n, ev) => (c, m, plan p, e, n, ev))
  next
  (fun (c, m, p, e, n, ev) => machine.step c m (.BeginRead p e n) ev)
  (fun (c, m, p, e, n, ev) => Of.sylvanite_tokens.machine.step.tr c m (.BeginRead p e n) ev)
  (fun (c, m, p, e, n, ev) => Of.sylvanite_tokens.machine.step.sim c m (.BeginRead p e n) ev)
sim_theorem begin_swap : SimulatesTo (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × U8 × machine.Event)
  (fun (c, m, p, e, n, ev) => (c, m, plan p, e, n, ev))
  next
  (fun (c, m, p, e, n, ev) => machine.step c m (.BeginSwap p e n) ev)
  (fun (c, m, p, e, n, ev) => Of.sylvanite_tokens.machine.step.tr c m (.BeginSwap p e n) ev)
  (fun (c, m, p, e, n, ev) => Of.sylvanite_tokens.machine.step.sim c m (.BeginSwap p e n) ev)
sim_theorem nonces : SimulatesTo (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × Bytes)
  (fun (c, m, p, e, b) => (c, m, plan p, e, lenV b))
  (next)
  (fun (c, m, p, e, b) => machine.step c m (.Nonces p e) (.Bytes b))
  (fun (c, m, p, e, b) => Of.sylvanite_tokens.machine.step.tr c m (.Nonces p e) (.Bytes b))
  (fun (c, m, p, e, b) => Of.sylvanite_tokens.machine.step.sim c m (.Nonces p e) (.Bytes b))
sim_theorem blind : SimulatesTo (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec Bytes × Bytes)
  (fun (c, m, p, e, ns, rs, ev) => (c, m, plan p, e, lenV ns, lens rs, lenV ev))
  (next)
  (fun (c, m, p, e, ns, rs, ev) => machine.step c m (.Blind p e ns rs) (.Bytes ev))
  (fun (c, m, p, e, ns, rs, ev) => Of.sylvanite_tokens.machine.step.tr c m (.Blind p e ns rs) (.Bytes ev))
  (fun (c, m, p, e, ns, rs, ev) => Of.sylvanite_tokens.machine.step.sim c m (.Blind p e ns rs) (.Bytes ev))
sim_theorem blind_other : SimulatesTo (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec Bytes × machine.Event)
  (fun (c, m, p, e, ns, rs, ev) => (c, m, plan p, e, lenV ns, lens rs, ev))
  (next)
  (fun (c, m, p, e, ns, rs, ev) => machine.step c m (.Blind p e ns rs) ev)
  (fun (c, m, p, e, ns, rs, ev) => Of.sylvanite_tokens.machine.step.tr c m (.Blind p e ns rs) ev)
  (fun (c, m, p, e, ns, rs, ev) => Of.sylvanite_tokens.machine.step.sim c m (.Blind p e ns rs) ev)
sim_theorem post : SimulatesTo (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × alloc.vec.Vec (Array U8 32#usize) × machine.Event)
  (fun (c, m, p, e, ns, ev) => (c, m, plan p, e, lenV ns, ev))
  (next)
  (fun (c, m, p, e, ns, ev) => machine.step c m (.Post p e ns) ev)
  (fun (c, m, p, e, ns, ev) => Of.sylvanite_tokens.machine.step.tr c m (.Post p e ns) ev)
  (fun (c, m, p, e, ns, ev) => Of.sylvanite_tokens.machine.step.sim c m (.Post p e ns) ev)
sim_theorem finalize : SimulatesTo (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec (Array U8 num(digestBytes)#usize) × alloc.vec.Vec Bytes × Usize × alloc.vec.Vec (Array U8 num(digestBytes)#usize))
  (fun (c, m, p, e, ns, ys, rs, i, o) => (c, m, plan p, e, lenV ns, lenV ys, rs, i, lenV o))
  (next)
  (fun (c, m, p, e, ns, ys, rs, i, o) => machine.step c m (.Finalize p e ns ys rs i) (.Outputs o))
  (fun (c, m, p, e, ns, ys, rs, i, o) => Of.sylvanite_tokens.machine.step.tr c m (.Finalize p e ns ys rs i) (.Outputs o))
  (fun (c, m, p, e, ns, ys, rs, i, o) => Of.sylvanite_tokens.machine.step.sim c m (.Finalize p e ns ys rs i) (.Outputs o))
sim_theorem finalize_other : SimulatesTo (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec (Array U8 num(digestBytes)#usize) × alloc.vec.Vec Bytes × Usize × machine.Event)
  (fun (c, m, p, e, ns, ys, rs, i, ev) => (c, m, plan p, e, lenV ns, lenV ys, rs, i, ev))
  (next)
  (fun (c, m, p, e, ns, ys, rs, i, ev) => machine.step c m (.Finalize p e ns ys rs i) ev)
  (fun (c, m, p, e, ns, ys, rs, i, ev) => Of.sylvanite_tokens.machine.step.tr c m (.Finalize p e ns ys rs i) ev)
  (fun (c, m, p, e, ns, ys, rs, i, ev) => Of.sylvanite_tokens.machine.step.sim c m (.Finalize p e ns ys rs i) ev)
sim_theorem add_read : SimulatesTo (X := accept.Config × machine.Memory × machine.Plan × alloc.vec.Vec record.Held × Bytes)
  (fun (c, m, p, g, b) => (c, m, plan p, mapV stored g, lenV b))
  next
  (fun (c, m, p, g, b) => machine.step c m (.AddRead p g) (.Bytes b))
  (fun (c, m, p, g, b) => Of.sylvanite_tokens.machine.step.tr c m (.AddRead p g) (.Bytes b))
  (fun (c, m, p, g, b) => Of.sylvanite_tokens.machine.step.sim c m (.AddRead p g) (.Bytes b))
sim_theorem add_read_other : SimulatesTo (X := accept.Config × machine.Memory × machine.Plan × alloc.vec.Vec record.Held × machine.Event)
  (fun (c, m, p, g, ev) => (c, m, plan p, mapV stored g, ev))
  next
  (fun (c, m, p, g, ev) => machine.step c m (.AddRead p g) ev)
  (fun (c, m, p, g, ev) => Of.sylvanite_tokens.machine.step.tr c m (.AddRead p g) ev)
  (fun (c, m, p, g, ev) => Of.sylvanite_tokens.machine.step.sim c m (.AddRead p g) ev)
sim_theorem add_swap : SimulatesTo (X := accept.Config × machine.Memory × machine.Plan × alloc.vec.Vec record.Held × machine.Event)
  (fun (c, m, p, g, ev) => (c, m, plan p, mapV stored g, ev))
  next
  (fun (c, m, p, g, ev) => machine.step c m (.AddSwap p g) ev)
  (fun (c, m, p, g, ev) => Of.sylvanite_tokens.machine.step.tr c m (.AddSwap p g) ev)
  (fun (c, m, p, g, ev) => Of.sylvanite_tokens.machine.step.sim c m (.AddSwap p g) ev)
sim_theorem refund_read : SimulatesTo (X := accept.Config × machine.Memory × U64 × record.Held × U8 × machine.Event)
  (fun (c, m, t, x, n, ev) => (c, m, t, stored x, n, ev))
  (next)
  (fun (c, m, t, x, n, ev) => machine.step c m (.RefundRead t (.Show x) n) ev)
  (fun (c, m, t, x, n, ev) => Of.sylvanite_tokens.machine.step.tr c m (.RefundRead t (.Show x) n) ev)
  (fun (c, m, t, x, n, ev) => Of.sylvanite_tokens.machine.step.sim c m (.RefundRead t (.Show x) n) ev)
sim_theorem refund_swap : SimulatesTo (X := accept.Config × machine.Memory × U64 × record.Held × U8 × machine.Event)
  (fun (c, m, t, x, n, ev) => (c, m, t, stored x, n, ev))
  (next)
  (fun (c, m, t, x, n, ev) => machine.step c m (.RefundSwap t (.Show x) n) ev)
  (fun (c, m, t, x, n, ev) => Of.sylvanite_tokens.machine.step.tr c m (.RefundSwap t (.Show x) n) ev)
  (fun (c, m, t, x, n, ev) => Of.sylvanite_tokens.machine.step.sim c m (.RefundSwap t (.Show x) n) ev)
-- The arm of `step` for ForgetRead, written out.
sim_theorem forget_arm : SimulatesTo (X := accept.Config × machine.Memory × Bytes)
  (fun (c, m, b) => (c, m, lenV b))
  next
  (fun (c, m, b) => do let p ← machine.forget_read (.Bytes b); Result.ok (p, m))
  (fun (c, m, b) => Tr.arm 23 (Tr.seq (Tr.call (Of.sylvanite_tokens.machine.forget_read.tr (.Bytes b)))
    (machine.forget_read (.Bytes b)) fun p => [Ev.op]))
  (fun (c, m, b) => Sim.arm 23 ((Of.sylvanite_tokens.machine.forget_read.sim (.Bytes b)).call.bind
    fun p => Sim.prim (Result.ok (p, m)) [Ev.op]))
theorem forget_read : SimulatesTo (X := accept.Config × machine.Memory × Bytes)
  (fun (c, m, b) => (c, m, lenV b))
  next
  (fun (c, m, b) => machine.step c m .ForgetRead (.Bytes b))
  (fun (c, m, b) => Of.sylvanite_tokens.machine.step.tr c m .ForgetRead (.Bytes b))
  (fun (c, m, b) => Of.sylvanite_tokens.machine.step.sim c m .ForgetRead (.Bytes b)) := forget_arm

end Sylvanite.Leak.Tokens
