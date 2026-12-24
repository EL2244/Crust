import Sylvanite.Spec.Code.ApiDefs
import Sylvanite.Spec.Fault
import Sylvanite.TCB.Traces.Faults
/-!
Faults in BlindEvaluate of api.rs, for one loaded server. Covered: a lasting change of one stored copy of the
decryption key, at any time, or a wrong result of one of the two computations of the response. Not covered here: the
proof check and its matrix, and what both computations read (for stored data see SumDefs.lean); both computations wrong;
the comparisons themselves; faults that crash or stall a call. That a computation returns on a copy that changes
while it runs is assumed.
-/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Api

/-- What a fault does to one call: the two comparisons of the copies read `before` and `after`, and the two
computations return `f r` and `g r` in place of `r`. -/
structure Hit where
  (before after : api.Server)
  (f g : Buf → Buf)

/-- The request has a length that the server reads. -/
def Fits (n : Sizes) (req : Str) : Prop := n.minReq ≤ req.length ∧ req.length ≤ n.maxReq

/-- The translated `blind_evaluate` with its four calls under `x`. -/
noncomputable def faulty (srv : api.Server) (x : Hit) : Str → Str → Out Buf :=
  Leak.Of.sylvanite_core.api.Server.blind_evaluate.calling
    (fun _ => x.before.damaged)
    (fun cx k info req => Std.bind (server.blind_evaluate cx k info req) fun
      | .Ok r => .ok (.Ok (x.f r))
      | .Err e => .ok (.Err e))
    (fun s req info => Std.bind (s.again req info) fun o => .ok (x.g o))
    (fun _ => x.after.conclude) srv

/-- The copies differ at one of the comparisons, or one computation is right. -/
def Hit.Single (x : Hit) : Prop := Damaged x.before ∨ Damaged x.after ∨ x.f = id ∨ x.g = id

/-- When a lasting change lands, for one call: before its first comparison, between the two, or after the last. -/
inductive When | early | late | past

/-- `x` is what such a change can do to a call of `srv`. -/
def Hit.Lasting (x : Hit) (srv : api.Server) : When → Prop
  | .early => Damaged x.before
  | .late => ¬ Damaged x.before ∧ Damaged x.after
  | .past => x = ⟨srv, srv, id, id⟩

open Classical in
/-- The reply under a lasting change. `key` is the public part of the key and `right` the faultless reply. -/
noncomputable def told (cx : params_ctx.Ctx) (n : Sizes) (key : keygen.Key) (right : Out Buf) (req info : Str) :
    When → Out Buf
  | .early => if Fits n req then bad .Fault else bad .InvalidRequest
  | .late => if Fits n req then
      Std.bind (server.verify_request cx key info req) fun
        | some _ => bad .Fault
        | none => bad .InvalidRequest
    else bad .InvalidRequest
  | .past => right

open Classical in
structure Tolerant (cx : params_ctx.Ctx) (n : Sizes) : Prop where
  /-- Without a fault `faulty` is the code, for any server value. -/
  shape : ∀ srv : api.Server, faulty srv ⟨srv, srv, id, id⟩ = srv.blind_evaluate
  /-- Copies that differ when the call starts: the reply depends on the length of the request only. -/
  early : ∀ (srv : api.Server) req info, srv.cx = cx → Damaged srv →
    srv.blind_evaluate req info = if Fits n req then bad .Fault else bad .InvalidRequest
  /-- A lasting change at any time: whatever was computed from the changed copy, the reply follows from the time,
  the request, the public key and the faultless reply. -/
  lasting : ∀ srv (x : Hit) w req info, IsServer cx srv → srv.check = true → x.Lasting srv w →
    faulty srv x req info = told cx n srv.key.key (srv.blind_evaluate req info) req info w
  /-- One wrong computation: the right reply or Fault. Which one may depend on the key. -/
  wrong : ∀ srv f req info r, IsServer cx srv → srv.check = true → srv.blind_evaluate req info = good r →
    faulty srv ⟨srv, srv, f, id⟩ req info = (if f r = r then good r else bad .Fault) ∧
    faulty srv ⟨srv, srv, id, f⟩ req info = if f r = r then good r else bad .Fault
  /-- This is `Fault.RightOrFault`, for every hash function, so `Fault.Price` applies. -/
  single : ∀ srv (x : Hit) req info, IsServer cx srv → srv.check = true → x.Single →
    faulty srv x req info = srv.blind_evaluate req info ∨ faulty srv x req info = bad .Fault
  /-- Behind the latch, with such a fault in every call, chosen in any way: a client sees the faultless server,
  switched off at some move. -/
  stops : ∀ srv (x : ℕ → Str × Str → Hit), IsServer cx srv → srv.check = true → (∀ i q, (x i q).Single) →
    ∀ A m, ∃ k ≤ m,
    Fault.view (bad .Fault) (fun i q => faulty srv (x i q) q.1 q.2) A m =
      Fault.view (bad .Fault) (Fault.cut (bad .Fault) (fun _ q => srv.blind_evaluate q.1 q.2) k) A m

/-- The verdict for one suite. -/
def Tolerates (s : params.Suite) (n : Sizes) : Prop := ∃ cx, params_ctx.Ctx.new s = .ok cx ∧ Tolerant cx n

end Sylvanite.Impl.Api
