import Sylvanite.Spec.Claims.Call
import Sylvanite.Spec.Traced.Says.Tokens
import Sylvanite.Spec.Traced.Tokens
/-! The calls of Proof/Leak/Tokens.lean under the claim ct. Written by tools/gen/claim_calls.py. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open sylvanite_tokens sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak.Tokens

noncomputable def calls : List Claim.Calls := [
  -- mac
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := Array U8 32#usize × Slice U8)
    (fun (k, m) => mac.mac k m)
    (fun (k, m) => lenS m)
    (fun _ => ())
    (fun (k, m) => Of.sylvanite_tokens.mac.mac.tr Of.shake.tr k m)
    (fun (k, m) => Of.sylvanite_tokens.mac.mac.sim Of.shake.tr Of.shake.sim k m)
    (some fun (k, m) => [])⟩,
  -- check
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := Array U8 32#usize × Slice U8 × Slice U8)
    (fun (k, m, t) => mac.check k m t)
    (fun (k, m, t) => (lenS m, lenS t))
    (id)
    (fun (k, m, t) => Of.sylvanite_tokens.mac.check.tr Of.shake.tr k m t)
    (fun (k, m, t) => Of.sylvanite_tokens.mac.check.sim Of.shake.tr Of.shake.sim k m t)
    (some fun (k, m, t) => Says.Tokens.check k m t)⟩,
  -- sha256
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := Slice U8)
    (fun m => sha256.sha256 m)
    (fun m => lenS m)
    (fun _ => ())
    (fun m => Of.sylvanite_tokens.sha256.sha256.tr m)
    (fun m => Of.sylvanite_tokens.sha256.sha256.sim m)
    (some fun m => [])⟩,
  -- encode
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := Slice U8)
    (fun m => b64.encode m)
    (fun m => lenS m)
    (lenV)
    (fun m => Of.sylvanite_tokens.b64.encode.tr m)
    (fun m => Of.sylvanite_tokens.b64.encode.sim m)
    (some fun m => [])⟩,
  -- decode
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := Slice U8)
    (fun m => b64.decode m)
    (fun m => lenS m)
    (Option.map lenV)
    (fun m => Of.sylvanite_tokens.b64.decode.tr m)
    (fun m => Of.sylvanite_tokens.b64.decode.sim m)
    (some fun m => Says.Tokens.decode m)⟩,
  -- offer
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := origin.Origin × U64)
    (fun (o, now) => origin.offer o now)
    (fun (o, now) => (origin o, now))
    (okView fun _ => ())
    (fun (o, now) => Of.sylvanite_tokens.origin.offer.tr Of.shake.tr o now)
    (fun (o, now) => Of.sylvanite_tokens.origin.offer.sim Of.shake.tr Of.shake.sim o now)
    (some fun (o, now) => [])⟩,
  -- origin_check
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := origin.Origin × auth.Credential × U64)
    (fun (o, c, now) => origin.check o c now)
    (fun (o, c, now) => (origin o, credential c, now))
    (okView claim)
    (fun (o, c, now) => Of.sylvanite_tokens.origin.check.tr Of.shake.tr o c now)
    (fun (o, c, now) => Of.sylvanite_tokens.origin.check.sim Of.shake.tr Of.shake.sim o c now)
    (some fun (o, c, now) => Says.Tokens.originCheck o c now)⟩,
  -- write_credential
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := auth.Credential)
    (fun c => auth.write_credential c)
    (fun c => credential c)
    (lenV)
    (fun c => Of.sylvanite_tokens.auth.write_credential.tr c)
    (fun c => Of.sylvanite_tokens.auth.write_credential.sim c)
    (some fun c => [])⟩,
  -- write_wallet
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := record.Wallet)
    (fun w => record.write_wallet w)
    (fun w => (w.version, mapV stored w.held))
    (lenV)
    (fun w => Of.sylvanite_tokens.record.write_wallet.tr w)
    (fun w => Of.sylvanite_tokens.record.write_wallet.sim w)
    (some fun w => [])⟩,
  -- read_wallet
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := Slice U8)
    (fun b => record.read_wallet b)
    (fun b => lenS b)
    (Option.map fun w => (w.version, mapV stored w.held))
    (fun b => Of.sylvanite_tokens.record.read_wallet.tr b)
    (fun b => Of.sylvanite_tokens.record.read_wallet.sim b)
    (some fun b => Says.Tokens.readWallet b)⟩,
  -- due_read
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × machine.Plan × machine.Event)
    (fun (c, m, p, ev) => machine.step c m (.DueRead p) ev)
    (fun (c, m, p, ev) => (c, m, plan p, ev))
    next
    (fun (c, m, p, ev) => Of.sylvanite_tokens.machine.step.tr c m (.DueRead p) ev)
    (fun (c, m, p, ev) => Of.sylvanite_tokens.machine.step.sim c m (.DueRead p) ev)
    (some fun (c, m, p, ev) => Says.Tokens.step c (.DueRead p) ev)⟩,
  -- listed
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × machine.Plan × Bytes × Bytes × machine.Event)
    (fun (c, m, p, o, n, ev) => machine.step c m (.List p o n) ev)
    (fun (c, m, p, o, n, ev) => (c, m, plan p, o, n, ev))
    next
    (fun (c, m, p, o, n, ev) => Of.sylvanite_tokens.machine.step.tr c m (.List p o n) ev)
    (fun (c, m, p, o, n, ev) => Of.sylvanite_tokens.machine.step.sim c m (.List p o n) ev)
    (some fun (c, m, p, o, n, ev) => Says.Tokens.step c (.List p o n) ev)⟩,
  -- due_swap
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × machine.Plan × machine.Event)
    (fun (c, m, p, ev) => machine.step c m (.DueSwap p) ev)
    (fun (c, m, p, ev) => (c, m, plan p, ev))
    next
    (fun (c, m, p, ev) => Of.sylvanite_tokens.machine.step.tr c m (.DueSwap p) ev)
    (fun (c, m, p, ev) => Of.sylvanite_tokens.machine.step.sim c m (.DueSwap p) ev)
    (some fun (c, m, p, ev) => [])⟩,
  -- take_read
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × machine.Plan × Bytes)
    (fun (c, m, p, b) => machine.step c m (.TakeRead p) (.Bytes b))
    (fun (c, m, p, b) => (c, m, plan p, lenV b))
    next
    (fun (c, m, p, b) => Of.sylvanite_tokens.machine.step.tr c m (.TakeRead p) (.Bytes b))
    (fun (c, m, p, b) => Of.sylvanite_tokens.machine.step.sim c m (.TakeRead p) (.Bytes b))
    (some fun (c, m, p, b) => Says.Tokens.step c (.TakeRead p) (.Bytes b))⟩,
  -- take_swap
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × record.Held × machine.Event)
    (fun (c, m, x, ev) => machine.step c m (.TakeSwap x) ev)
    (fun (c, m, x, ev) => (c, m, stored x, ev))
    next
    (fun (c, m, x, ev) => Of.sylvanite_tokens.machine.step.tr c m (.TakeSwap x) ev)
    (fun (c, m, x, ev) => Of.sylvanite_tokens.machine.step.sim c m (.TakeSwap x) ev)
    (some fun (c, m, x, ev) => [])⟩,
  -- key_read
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × machine.Event)
    (fun (c, m, p, e, ev) => machine.step c m (.KeyRead p e) ev)
    (fun (c, m, p, e, ev) => (c, m, plan p, e, ev))
    next
    (fun (c, m, p, e, ev) => Of.sylvanite_tokens.machine.step.tr c m (.KeyRead p e) ev)
    (fun (c, m, p, e, ev) => Of.sylvanite_tokens.machine.step.sim c m (.KeyRead p e) ev)
    (some fun (c, m, p, e, ev) => [])⟩,
  -- key_check
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × Bytes × machine.Event)
    (fun (c, m, p, e, o, ev) => machine.step c m (.KeyCheck p e o) ev)
    (fun (c, m, p, e, o, ev) => (c, m, plan p, e, o, ev))
    next
    (fun (c, m, p, e, o, ev) => Of.sylvanite_tokens.machine.step.tr c m (.KeyCheck p e o) ev)
    (fun (c, m, p, e, o, ev) => Of.sylvanite_tokens.machine.step.sim c m (.KeyCheck p e o) ev)
    (some fun (c, m, p, e, o, ev) => [])⟩,
  -- key_old
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × Bytes × machine.Event)
    (fun (c, m, p, e, o, ev) => machine.step c m (.KeyOld p e o) ev)
    (fun (c, m, p, e, o, ev) => (c, m, plan p, e, o, ev))
    next
    (fun (c, m, p, e, o, ev) => Of.sylvanite_tokens.machine.step.tr c m (.KeyOld p e o) ev)
    (fun (c, m, p, e, o, ev) => Of.sylvanite_tokens.machine.step.sim c m (.KeyOld p e o) ev)
    (some fun (c, m, p, e, o, ev) => [])⟩,
  -- key_get
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × Bytes × machine.Event)
    (fun (c, m, p, e, o, ev) => machine.step c m (.KeyGet p e o) ev)
    (fun (c, m, p, e, o, ev) => (c, m, plan p, e, o, ev))
    next
    (fun (c, m, p, e, o, ev) => Of.sylvanite_tokens.machine.step.tr c m (.KeyGet p e o) ev)
    (fun (c, m, p, e, o, ev) => Of.sylvanite_tokens.machine.step.sim c m (.KeyGet p e o) ev)
    (some fun (c, m, p, e, o, ev) => [])⟩,
  -- key_new
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × Bytes × Bytes × machine.Event)
    (fun (c, m, p, e, o, k, ev) => machine.step c m (.KeyNew p e o k) ev)
    (fun (c, m, p, e, o, k, ev) => (c, m, plan p, e, o, k, ev))
    next
    (fun (c, m, p, e, o, k, ev) => Of.sylvanite_tokens.machine.step.tr c m (.KeyNew p e o k) ev)
    (fun (c, m, p, e, o, k, ev) => Of.sylvanite_tokens.machine.step.sim c m (.KeyNew p e o k) ev)
    (some fun (c, m, p, e, o, k, ev) => [])⟩,
  -- key_seal
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × Bytes × Bytes × machine.Event)
    (fun (c, m, p, e, o, k, ev) => machine.step c m (.KeySeal p e o k) ev)
    (fun (c, m, p, e, o, k, ev) => (c, m, plan p, e, o, k, ev))
    next
    (fun (c, m, p, e, o, k, ev) => Of.sylvanite_tokens.machine.step.tr c m (.KeySeal p e o k) ev)
    (fun (c, m, p, e, o, k, ev) => Of.sylvanite_tokens.machine.step.sim c m (.KeySeal p e o k) ev)
    (some fun (c, m, p, e, o, k, ev) => [])⟩,
  -- key_swap
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × machine.Event)
    (fun (c, m, p, e, ev) => machine.step c m (.KeySwap p e) ev)
    (fun (c, m, p, e, ev) => (c, m, plan p, e, ev))
    next
    (fun (c, m, p, e, ev) => Of.sylvanite_tokens.machine.step.tr c m (.KeySwap p e) ev)
    (fun (c, m, p, e, ev) => Of.sylvanite_tokens.machine.step.sim c m (.KeySwap p e) ev)
    (some fun (c, m, p, e, ev) => [])⟩,
  -- begin_read
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × U8 × machine.Event)
    (fun (c, m, p, e, n, ev) => machine.step c m (.BeginRead p e n) ev)
    (fun (c, m, p, e, n, ev) => (c, m, plan p, e, n, ev))
    next
    (fun (c, m, p, e, n, ev) => Of.sylvanite_tokens.machine.step.tr c m (.BeginRead p e n) ev)
    (fun (c, m, p, e, n, ev) => Of.sylvanite_tokens.machine.step.sim c m (.BeginRead p e n) ev)
    (some fun (c, m, p, e, n, ev) => Says.Tokens.step c (.BeginRead p e n) ev)⟩,
  -- begin_swap
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × U8 × machine.Event)
    (fun (c, m, p, e, n, ev) => machine.step c m (.BeginSwap p e n) ev)
    (fun (c, m, p, e, n, ev) => (c, m, plan p, e, n, ev))
    next
    (fun (c, m, p, e, n, ev) => Of.sylvanite_tokens.machine.step.tr c m (.BeginSwap p e n) ev)
    (fun (c, m, p, e, n, ev) => Of.sylvanite_tokens.machine.step.sim c m (.BeginSwap p e n) ev)
    (some fun (c, m, p, e, n, ev) => [])⟩,
  -- nonces
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × Bytes)
    (fun (c, m, p, e, b) => machine.step c m (.Nonces p e) (.Bytes b))
    (fun (c, m, p, e, b) => (c, m, plan p, e, lenV b))
    (next)
    (fun (c, m, p, e, b) => Of.sylvanite_tokens.machine.step.tr c m (.Nonces p e) (.Bytes b))
    (fun (c, m, p, e, b) => Of.sylvanite_tokens.machine.step.sim c m (.Nonces p e) (.Bytes b))
    (some fun (c, m, p, e, b) => [])⟩,
  -- blind
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec Bytes × Bytes)
    (fun (c, m, p, e, ns, rs, ev) => machine.step c m (.Blind p e ns rs) (.Bytes ev))
    (fun (c, m, p, e, ns, rs, ev) => (c, m, plan p, e, lenV ns, lens rs, lenV ev))
    (next)
    (fun (c, m, p, e, ns, rs, ev) => Of.sylvanite_tokens.machine.step.tr c m (.Blind p e ns rs) (.Bytes ev))
    (fun (c, m, p, e, ns, rs, ev) => Of.sylvanite_tokens.machine.step.sim c m (.Blind p e ns rs) (.Bytes ev))
    (some fun (c, m, p, e, ns, rs, ev) => [])⟩,
  -- blind_other
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec Bytes × machine.Event)
    (fun (c, m, p, e, ns, rs, ev) => machine.step c m (.Blind p e ns rs) ev)
    (fun (c, m, p, e, ns, rs, ev) => (c, m, plan p, e, lenV ns, lens rs, ev))
    (next)
    (fun (c, m, p, e, ns, rs, ev) => Of.sylvanite_tokens.machine.step.tr c m (.Blind p e ns rs) ev)
    (fun (c, m, p, e, ns, rs, ev) => Of.sylvanite_tokens.machine.step.sim c m (.Blind p e ns rs) ev)
    (some fun (c, m, p, e, ns, rs, ev) => [])⟩,
  -- post
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × alloc.vec.Vec (Array U8 32#usize) × machine.Event)
    (fun (c, m, p, e, ns, ev) => machine.step c m (.Post p e ns) ev)
    (fun (c, m, p, e, ns, ev) => (c, m, plan p, e, lenV ns, ev))
    (next)
    (fun (c, m, p, e, ns, ev) => Of.sylvanite_tokens.machine.step.tr c m (.Post p e ns) ev)
    (fun (c, m, p, e, ns, ev) => Of.sylvanite_tokens.machine.step.sim c m (.Post p e ns) ev)
    (some fun (c, m, p, e, ns, ev) => Says.Tokens.step c (.Post p e ns) ev)⟩,
  -- finalize
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec (Array U8 num(digestBytes)#usize) × alloc.vec.Vec Bytes × Usize × alloc.vec.Vec (Array U8 num(digestBytes)#usize))
    (fun (c, m, p, e, ns, ys, rs, i, o) => machine.step c m (.Finalize p e ns ys rs i) (.Outputs o))
    (fun (c, m, p, e, ns, ys, rs, i, o) => (c, m, plan p, e, lenV ns, lenV ys, rs, i, lenV o))
    (next)
    (fun (c, m, p, e, ns, ys, rs, i, o) => Of.sylvanite_tokens.machine.step.tr c m (.Finalize p e ns ys rs i) (.Outputs o))
    (fun (c, m, p, e, ns, ys, rs, i, o) => Of.sylvanite_tokens.machine.step.sim c m (.Finalize p e ns ys rs i) (.Outputs o))
    (some fun (c, m, p, e, ns, ys, rs, i, o) => [])⟩,
  -- finalize_other
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × machine.Plan × directory.Entry × alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec (Array U8 num(digestBytes)#usize) × alloc.vec.Vec Bytes × Usize × machine.Event)
    (fun (c, m, p, e, ns, ys, rs, i, ev) => machine.step c m (.Finalize p e ns ys rs i) ev)
    (fun (c, m, p, e, ns, ys, rs, i, ev) => (c, m, plan p, e, lenV ns, lenV ys, rs, i, ev))
    (next)
    (fun (c, m, p, e, ns, ys, rs, i, ev) => Of.sylvanite_tokens.machine.step.tr c m (.Finalize p e ns ys rs i) ev)
    (fun (c, m, p, e, ns, ys, rs, i, ev) => Of.sylvanite_tokens.machine.step.sim c m (.Finalize p e ns ys rs i) ev)
    (some fun (c, m, p, e, ns, ys, rs, i, ev) => [])⟩,
  -- add_read
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × machine.Plan × alloc.vec.Vec record.Held × Bytes)
    (fun (c, m, p, g, b) => machine.step c m (.AddRead p g) (.Bytes b))
    (fun (c, m, p, g, b) => (c, m, plan p, mapV stored g, lenV b))
    next
    (fun (c, m, p, g, b) => Of.sylvanite_tokens.machine.step.tr c m (.AddRead p g) (.Bytes b))
    (fun (c, m, p, g, b) => Of.sylvanite_tokens.machine.step.sim c m (.AddRead p g) (.Bytes b))
    (some fun (c, m, p, g, b) => Says.Tokens.step c (.AddRead p g) (.Bytes b))⟩,
  -- add_read_other
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × machine.Plan × alloc.vec.Vec record.Held × machine.Event)
    (fun (c, m, p, g, ev) => machine.step c m (.AddRead p g) ev)
    (fun (c, m, p, g, ev) => (c, m, plan p, mapV stored g, ev))
    next
    (fun (c, m, p, g, ev) => Of.sylvanite_tokens.machine.step.tr c m (.AddRead p g) ev)
    (fun (c, m, p, g, ev) => Of.sylvanite_tokens.machine.step.sim c m (.AddRead p g) ev)
    (some fun (c, m, p, g, ev) => Says.Tokens.step c (.AddRead p g) ev)⟩,
  -- add_swap
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × machine.Plan × alloc.vec.Vec record.Held × machine.Event)
    (fun (c, m, p, g, ev) => machine.step c m (.AddSwap p g) ev)
    (fun (c, m, p, g, ev) => (c, m, plan p, mapV stored g, ev))
    next
    (fun (c, m, p, g, ev) => Of.sylvanite_tokens.machine.step.tr c m (.AddSwap p g) ev)
    (fun (c, m, p, g, ev) => Of.sylvanite_tokens.machine.step.sim c m (.AddSwap p g) ev)
    (some fun (c, m, p, g, ev) => [])⟩,
  -- refund_read
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × U64 × record.Held × U8 × machine.Event)
    (fun (c, m, t, x, n, ev) => machine.step c m (.RefundRead t (.Show x) n) ev)
    (fun (c, m, t, x, n, ev) => (c, m, t, stored x, n, ev))
    (next)
    (fun (c, m, t, x, n, ev) => Of.sylvanite_tokens.machine.step.tr c m (.RefundRead t (.Show x) n) ev)
    (fun (c, m, t, x, n, ev) => Of.sylvanite_tokens.machine.step.sim c m (.RefundRead t (.Show x) n) ev)
    (some fun (c, m, t, x, n, ev) => Says.Tokens.step c (.RefundRead t (.Show x) n) ev)⟩,
  -- refund_swap
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × U64 × record.Held × U8 × machine.Event)
    (fun (c, m, t, x, n, ev) => machine.step c m (.RefundSwap t (.Show x) n) ev)
    (fun (c, m, t, x, n, ev) => (c, m, t, stored x, n, ev))
    (next)
    (fun (c, m, t, x, n, ev) => Of.sylvanite_tokens.machine.step.tr c m (.RefundSwap t (.Show x) n) ev)
    (fun (c, m, t, x, n, ev) => Of.sylvanite_tokens.machine.step.sim c m (.RefundSwap t (.Show x) n) ev)
    (some fun (c, m, t, x, n, ev) => [])⟩,
  -- forget_read
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := accept.Config × machine.Memory × Bytes)
    (fun (c, m, b) => machine.step c m .ForgetRead (.Bytes b))
    (fun (c, m, b) => (c, m, lenV b))
    next
    (fun (c, m, b) => Of.sylvanite_tokens.machine.step.tr c m .ForgetRead (.Bytes b))
    (fun (c, m, b) => Of.sylvanite_tokens.machine.step.sim c m .ForgetRead (.Bytes b))
    (some fun (c, m, b) => Says.Tokens.step c .ForgetRead (.Bytes b))⟩]

end Sylvanite.Leak.Tokens
