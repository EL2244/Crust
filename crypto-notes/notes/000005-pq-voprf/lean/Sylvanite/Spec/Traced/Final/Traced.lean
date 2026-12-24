import Sylvanite.Spec.Code.Final.ApiCalls
import Sylvanite.Spec.Traced.Final.Dict
/-! The API as a scheme whose calls show their traces. The games give `derive` and `shorten` no leakage. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl.Code
open Final Bridge Leak Leak.Of.sylvanite_core

/-- The trace of each call. -/
structure Traces (c : Calls) where
  generate : Str → Trace
  (blindEval evaluate : c.SK → Str → Str → Trace)
  verify : c.SK → Str → Str → Str → Trace
  upkeep : c.SK → Trace
  validate : Str → Option Str → Trace
  stored : Str → Str → Trace
  blind : c.CK → Str → Strs → Str → Trace
  finalize : c.St → Str → Trace

/-- The flag of `Calls.scheme` and the trace, or `none` if the call does not return. -/
abbrev Seen := Option (Bool × Trace)

/-- Adds the trace `t`, which is `none` if the arguments could not be passed. -/
def seen {α : Type} (t : Option Trace) (x : Option Bool × α) : Seen × α := (x.1.map (·, t.getD []), x.2)

noncomputable def Calls.traced (c : Calls) (t : Traces c) {Leak} (S : Scheme Bytes (RB Bytes Block) Leak) :
    Scheme Bytes (RB Bytes Block) Seen :=
  let C := c.scheme S
  { C with
    keyGen := fun s => seen ((slice s).map t.generate) <$> C.keyGen s
    blindEval := fun k a b => seen (on₂ (t.blindEval k) a b) <$> C.blindEval k a b
    evaluate := fun k a b => seen (on₂ (t.evaluate k) a b) <$> C.evaluate k a b
    verify := fun k a b y => seen ((slice a).bind fun a => on₂ (t.verify k a) b y) <$> C.verify k a b y
    upkeep := fun k => seen (t.upkeep k) <$> C.upkeep k
    validate := fun pk r => seen (r.elim ((slice pk).map (t.validate · none))
      (on₂ (fun pk r => t.validate pk (some r)) pk)) <$> C.validate pk r
    stored := fun a b => seen (on₂ t.stored a b) <$> C.stored a b
    blind := fun k a xs => (fun rnd => seen ((vecs xs).bind fun v => on₂ (t.blind k · v) a rnd)
      (c.blindOn k a xs rnd)) <$> Comp.coin S.seed
    finalize := fun st r => Prod.map (seen ((slice r).map (t.finalize st))) id <$> C.finalize st r }

/-- `t` and, if `x` succeeds with `a`, `u a`. -/
def thenTr {α : Type} (t : Trace) (x : Out α) (u : α → Trace) : Trace := Tr.seq t x fun
  | .Ok a => u a
  | .Err _ => []

/-- The traces of `apiCalls` over the hash layer `h` with traces `d`: those of the functions that it calls,
in order. -/
noncomputable def tracesOn {O : Bytes → Block} (h : Hashing O) (d : HashTr h.toHashState) (id : U8)
    (twice : Bool) : Traces (@apiCalls O h id twice) :=
  letI := h.toHasher
  let reload (k : api.Server) := Tr.seq (api.Server.to_bytes.tr k) k.to_bytes fun sk =>
    api.Server.load.tr d id sk.deref
  let eval (k : api.Server) := Tr.seq (api.Server.evaluation_key.tr k) k.evaluation_key fun ek =>
    api.Evaluator.load.tr id ek.deref
  let atDigest (s : Str) (f : Array U8 num(digestBytes)#usize → Trace) :=
    if h : s.val.length = num(digestBytes) then f (.make _ s.val h) else []
  { generate := fun s => atDigest s fun s =>
      if twice then thenTr (api.Server.from_seed.tr d id s) (api.Server.from_seed id s) (reload ·.1)
      else thenTr (api.Server.generate.tr d id s) (api.Server.generate id s) (reload ·.1)
    blindEval := fun k t r => api.Server.blind_evaluate.tr d k r t
    evaluate := fun k t x => api.Server.evaluate.tr d k x t
    verify := fun k t x y => thenTr (eval k) (@evaluator id k) fun ev =>
      api.Evaluator.verify.tr d ev x t y
    upkeep := fun k => thenTr (reload k) (Std.bind k.to_bytes fun sk => api.Server.load id sk.deref) fun srv =>
      thenTr (eval srv) (@evaluator id srv) fun _ => api.Server.public_key.tr d srv
    validate := fun pk => fun
      | none => api.PublicKey.validate_any.tr d id pk
      | some r => thenTr (api.parse_ref.tr r) (api.parse_ref r) (api.PublicKey.validate.tr d id pk)
    stored := fun sh r => thenTr (api.parse_ref.tr r) (api.parse_ref r) (api.PublicKey.from_short.tr d id sh)
    blind := fun k t xs rnd => atDigest rnd (api.PublicKey.blind.tr d k xs t)
    finalize := fun st r => api.PublicKey.finalize.tr d st.1 st.2 r }

end Sylvanite.Impl.Code
