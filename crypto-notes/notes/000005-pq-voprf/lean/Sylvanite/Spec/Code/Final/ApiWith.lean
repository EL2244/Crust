import Sylvanite.Spec.Code.Final.ApiCalls
/-! The other ways in which a program can call code/core/src/api.rs, and the kinds of its errors. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Code
open Final error

/-- How a new key is made. `expecting` passes the reference that an earlier `generate` recorded. -/
inductive Make | generate | fromSeed | expecting

structure Options where
  make : Make
  /-- The fault check stays on. -/
  check : Bool
  /-- Direct evaluation goes through the exported evaluation key. -/
  exported : Bool
  /-- Finalize is `finalize_one` if the suite has one output. -/
  one : Bool

/-- `x`, or a panic if it returns an error of a kind outside `p`. -/
def kinds {α : Type} (p : ApiError → Bool) (x : Out α) : Out α := Std.bind x fun
  | .Ok a => .ok (.Ok a)
  | .Err e => if p e then .ok (.Err e) else .fail .panic

def made (id : U8) (s : Array U8 num(digestBytes)#usize) : Make → Out (api.Server × alloc.vec.Vec U8)
  | .generate => api.Server.generate id s
  | .fromSeed => api.Server.from_seed id s
  | .expecting => andThen (api.Server.generate id s) fun k =>
      Std.bind (api.Server.key_ref k.1) (api.Server.from_seed_expecting id s)

def longest (xs : Strs) : Usize :=
  xs.val.foldr (fun x m => if m.val ≤ x.length then x.len else m) 0#usize

def finalizeOne (st : api.PublicKey × api.Session) (r : Str) :
    Result (core.result.Result (List Bytes) ApiError × (api.PublicKey × api.Session)) :=
  Std.bind (api.PublicKey.finalize_one st.1 st.2 r) fun o => .ok (match o.1 with
    | .Ok y => .Ok [bytesV y.val]
    | .Err e => .Err e, st.1, o.2)

/-- `apiCalls` with the options `o`. Blind runs after `inputs_ok`, as in code/sylvanite, and upkeep
also runs `check_public_key`. Under `kinds`, an error of another kind than those named counts as a crash
(for `derive`, any error). `upkeep` and `shorten` return their errors, of whatever kind. -/
@[reducible] def apiWith (id : U8) (o : Options) : Calls :=
  { apiCalls id false with
    derive := fun m l => kinds (fun _ => false) ((apiCalls id false).derive m l)
    generate := fun s => kinds (· matches .KeyGen) <| withDigest s fun s =>
      andThen (made id s o.make) fun k => Std.bind (api.Server.to_bytes k.1) fun sk =>
        andThen (api.Server.load id sk.deref) fun srv =>
          Std.bind (if o.check then .ok srv else api.Server.skip_fault_check srv) fun srv =>
            .ok (.Ok (srv, bytesV k.2.val))
    blindEval := fun k t r => kinds (· matches .InvalidRequest) ((apiCalls id false).blindEval k t r)
    evaluate := fun k t x => kinds (· matches .InvalidInput) <|
      if o.exported then andThen (evaluator id k) fun ev =>
        mapOk (bytesV ·.val) (api.Evaluator.evaluate ev x t)
      else (apiCalls id false).evaluate k t x
    upkeep := fun k => Std.bind (api.Server.to_bytes k) fun sk =>
      andThen (api.Server.load id sk.deref) fun srv => andThen (evaluator id srv) fun _ =>
        andThen (api.Server.public_key srv) fun pk =>
          mapOk (fun _ => bytesV pk.val) (api.Server.check_public_key k pk.deref)
    validate := fun pk => fun
      | none => kinds (· matches .InvalidKey) (api.PublicKey.validate_any id pk)
      | some r => andThen (kinds (· matches .Deserialize) (api.parse_ref r)) fun r =>
          kinds (· matches .InvalidKey) (api.PublicKey.validate id pk r)
    stored := fun sh r => andThen (kinds (· matches .Deserialize) (api.parse_ref r)) fun r =>
      kinds (· matches .InvalidKey) (api.PublicKey.from_short id sh r)
    blind := fun k t xs rnd => kinds (· matches .InvalidInput | .Blind) <|
      Std.bind (api.PublicKey.inputs_ok k xs.len (longest xs)) fun b =>
        if b then (apiCalls id false).blind k t xs rnd else .ok (.Err .InvalidInput)
    finalize := fun st r => Std.bind
      (if o.one ∧ st.1.cx.s.n_main.val = 1 then finalizeOne st r else (apiCalls id false).finalize st r)
      fun x => Std.bind (kinds (· matches .Verify) (.ok x.1)) fun y => .ok (y, x.2) }

end Sylvanite.Impl.Code
