import Sylvanite.Spec.Code.Hashing
import Sylvanite.Spec.Code.Final.Code
import Sylvanite.Gen.Api
/-! The functions of code/core/src/api.rs as the calls of a scheme. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Code
open Final

abbrev Out (α : Type) := Result (core.result.Result α error.ApiError)

/-- Continues with `f` on success. -/
def andThen {α β : Type} (x : Out α) (f : α → Out β) : Out β := Std.bind x fun
  | .Ok a => f a
  | .Err e => .ok (.Err e)

def mapOk {α β : Type} (f : α → β) (x : Out α) : Out β := andThen x fun a => .ok (.Ok (f a))

/-- Passes a seed as an array. The games pass no other seeds. -/
def withDigest {α : Type} (s : Str) (f : Array U8 num(digestBytes)#usize → Out α) : Out α :=
  if h : s.val.length = num(digestBytes) then f (.make _ s.val h) else .ok (.Err .Deserialize)

def bytesOf {α : Type} (v : α → List U8) (x : Result α) : Bytes := (value x).elim [] fun a => bytesV (v a)

/-- The evaluation key of a server, exported and loaded. -/
def evaluator (id : U8) (srv : api.Server) : Out api.Evaluator :=
  Std.bind (api.Server.evaluation_key srv) fun ek => api.Evaluator.load id ek.deref

/-- The suite with number `id`. A new key is made by `from_seed` if `twice`, else by `generate`;
the server of the games is then loaded from the encoded secret key. -/
@[reducible] def apiCalls (id : U8) (twice : Bool) : Calls where
  SK := api.Server
  CK := api.PublicKey
  St := api.PublicKey × api.Session
  Err := error.ApiError
  invalid | .InvalidInput => true | _ => false
  derive m l := mapOk (bytesV ·.val) (api.derive_seed id m l)
  generate s := withDigest s fun s =>
    andThen (if twice then api.Server.from_seed id s else api.Server.generate id s) fun k =>
      Std.bind (api.Server.to_bytes k.1) fun sk =>
        mapOk (fun srv => (srv, bytesV k.2.val)) (api.Server.load id sk.deref)
  secret k := bytesOf (·.val) (api.Server.to_bytes k)
  ref k := bytesOf (·.val) (api.Server.key_ref k)
  blindEval k t r := mapOk (bytesV ·.val) (api.Server.blind_evaluate k r t)
  evaluate k t x := mapOk (bytesV ·.val) (api.Server.evaluate k x t)
  verify k t x y := Std.bind (evaluator id k) fun
    | .Ok ev => api.Evaluator.verify ev x t y
    | .Err _ => .fail .panic
  upkeep k := Std.bind (api.Server.to_bytes k) fun sk =>
    andThen (api.Server.load id sk.deref) fun srv => andThen (evaluator id srv) fun _ =>
      mapOk (bytesV ·.val) (api.Server.public_key srv)
  validate pk
    | none => api.PublicKey.validate_any id pk
    | some r => andThen (api.parse_ref r) (api.PublicKey.validate id pk)
  shorten pk := mapOk (bytesV ·.val) (api.PublicKey.shorten id pk)
  stored sh r := andThen (api.parse_ref r) (api.PublicKey.from_short id sh)
  cref k := bytesOf (·.val) (api.PublicKey.key_ref k)
  blind k t xs rnd := withDigest rnd fun rnd =>
    mapOk (fun o => (bytesV o.1.val, k, o.2)) (api.PublicKey.blind k xs t rnd)
  finalize st r := Std.bind (api.PublicKey.finalize st.1 st.2 r) fun o => .ok (match o.1 with
    | .Ok y => .Ok (y.val.map (bytesV ·.val))
    | .Err e => .Err e, st.1, o.2)
  spend st := (st.1, { st.2 with used := true })

end Sylvanite.Impl.Code
