import Sylvanite.Spec.Traced.Final.Traced
import Sylvanite.Spec.Code.Final.ApiWith
/-! The API with its traces, under the options of Spec/Code/Final/ApiWith.lean. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl.Code
open Final Bridge Leak Leak.Of.sylvanite_core

/-- A new key comes from `from_seed` or `generate`, and Blind runs with or without `inputs_ok`
(`guard`); the other fields are those of `Options`. -/
structure Mode where
  (twice guard check exported one : Bool)

def Mode.options (m : Mode) : Options :=
  ⟨if m.twice then .fromSeed else .generate, m.check, m.exported, m.one⟩

/-- The seed in the stored secret key. -/
def seedIn (k : api.Server) : Str := (slice (((bytesV k.sk.val).drop 2).take num(digestBytes))).getD k.sk.deref

section
variable {O : Bytes → Block} [Hashing O] (id : U8)

/-- The public key that upkeep computes. -/
def rekeyed (k : api.Server) : Out (alloc.vec.Vec U8) :=
  Std.bind k.to_bytes fun sk => andThen (api.Server.load id sk.deref) fun srv =>
    andThen (evaluator id srv) fun _ => srv.public_key

/-- `apiWith` with two changes. Without `guard`, Blind skips the test `inputs_ok`. Upkeep also makes
the key again with `from_seed_expecting`, and it is a crash if that releases another public key. -/
@[reducible] def apiMode (m : Mode) : Calls :=
  { apiWith id m.options with
    blind := fun k t xs rnd => if m.guard then (apiWith id m.options).blind k t xs rnd else
      kinds (· matches .InvalidInput | .Blind) ((apiCalls id false).blind k t xs rnd)
    upkeep := fun k => andThen ((apiWith id m.options).upkeep k) fun pk => Std.bind k.key_ref fun r =>
      andThen (withDigest (seedIn k) (api.Server.from_seed_expecting id · r)) fun o =>
        if bytesV o.2.val = pk then .ok (.Ok pk) else .fail .panic }
end

/-- The traces of the functions that `apiMode` calls, in order. -/
noncomputable def modeTraces {O : Bytes → Block} (h : Hashing O) (d : HashTr h.toHashState) (id : U8)
    (m : Mode) : Traces (@apiMode O h id m) :=
  letI := h.toHasher
  let t := tracesOn h d id m.twice
  { t with
    generate := fun s => thenTr (t.generate s) ((@apiCalls O h id m.twice).generate s) fun k =>
      if m.check then [] else api.Server.skip_fault_check.tr k.1
    evaluate := fun k a x => if m.exported then
        thenTr (Tr.seq (api.Server.evaluation_key.tr k) k.evaluation_key fun ek =>
          api.Evaluator.load.tr id ek.deref) (@evaluator id k) fun ev => api.Evaluator.evaluate.tr d ev x a
      else t.evaluate k a x
    upkeep := fun k => thenTr (t.upkeep k) (@rekeyed O h id k) fun pk =>
      thenTr (api.Server.check_public_key.tr d k pk.deref) (k.check_public_key pk.deref) fun _ =>
        Tr.seq (api.Server.key_ref.tr k) k.key_ref fun r =>
          if h : (seedIn k).val.length = num(digestBytes) then api.Server.from_seed_expecting.tr d id (.make _ _ h) r else []
    blind := fun k a xs rnd => if m.guard then
      Tr.seq (api.PublicKey.inputs_ok.tr k xs.len (longest xs)) (k.inputs_ok xs.len (longest xs)) fun b =>
        if b then t.blind k a xs rnd else []
      else t.blind k a xs rnd
    finalize := fun st r => if m.one ∧ st.1.cx.s.n_main.val = 1 then
      api.PublicKey.finalize_one.tr d st.1 st.2 r else t.finalize st r }

/-- The API of suite `id` over `h`, showing its traces. -/
noncomputable def modeOn {O : Bytes → Block} (h : Hashing O) (d : HashTr h.toHashState) (id : U8)
    (m : Mode) {Leak} (S : Scheme Bytes (RB Bytes Block) Leak) : Scheme Bytes (RB Bytes Block) Seen :=
  (@apiMode O h id m).traced (modeTraces h d id m) S

/-- The hash functions ask `O` and show `δ.d`. -/
noncomputable def tracedIn [δ : Dict] (id : U8) (m : Mode) {Leak} (S : Scheme Bytes (RB Bytes Block) Leak)
    (O : Bytes → Block) : Scheme Bytes (RB Bytes Block) Seen := modeOn (.oracle O) δ.d id m S

end Sylvanite.Impl.Code
