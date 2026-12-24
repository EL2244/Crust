import Meta.Num
import Sylvanite.TCB.Traces.Final.Complete
/-!
From the leakage of the specification and the public view of a call to the trace of the code: the
simulators run on zeros, with a hash function that returns zero. Only calls that check
public keys or requests ask the oracle.
-/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl.Code
open Final Bridge Leak Leak.Of.sylvanite_core
set_option linter.unusedSectionVars false
variable [δ : Dict]

/-- The trace that `s` returns on the tape `p`, and what it leaves of the tape. -/
def out {α : Type} (s : Sim α) (p : Tape) : Trace := (value (s p)).elim [] (·.2.1)
def rest {α : Type} (s : Sim α) (p : Tape) : Tape := (value (s p)).elim [] (·.2.2)

def zeros {α : Type} (x : α) (n : ℕ) : alloc.vec.Vec α :=
  if h : n ≤ Usize.max then .from (List.replicate n x) (by simpa using h) else .new α

@[reducible] noncomputable def zeroHash : Hasher := Hasher.oracle fun _ => 0
noncomputable abbrev zeroSim := (δ.pair (fun _ => 0) fun _ => 0).sd

variable (cx : params_ctx.Ctx) (P : Params)

/-! Objects of the right shape. -/
noncomputable def key₀ : keygen.Key :=
  let z n := zeros 0#u64 (n * P.N)
  let w := (P.e + 1) * P.m
  let body : wire.Body := ⟨.repeat _ 0#u64, z (P.n * P.m), z (P.n * w), z (P.m * w)⟩
  (value (keygen.expand_key.sim cx (.repeat _ 0#u64) (z (P.n * P.n)) body [])).elim
    ⟨.repeat _ 0#u64, z 0, body, .new _⟩ (·.1)
def ek₀ : server.EvalKey := ⟨.repeat _ 0#u64, zeros Api.zeroF (P.e + 1)⟩
noncomputable def server₀ : api.Server :=
  let st := zeros 0#u64 (P.m * P.n * P.N)
  ⟨cx, ⟨key₀ cx P, st, ek₀ P⟩, st, zeros 0#u8 num(3 * digestBytes + 3), true⟩
def session₀ (m : Mark) : api.Session :=
  let n := P.nMain + P.nChk
  ⟨cx.s.id, m.2.2, ⟨.repeat _ 0#u64, zeros 0#u8 m.1, (vecs (m.2.1.map (List.replicate · 0))).getD (.new _),
    zeros 0#u32 n, zeros Api.zeroF n, zeros 0#u8 (8 * P.ctWords)⟩⟩

attribute [local instance] zeroHash

/-- Exporting and loading the secret key, which shows `l`. -/
noncomputable def reload (l : Tape) : Trace :=
  out (api.Server.to_bytes.sim (server₀ cx P)) [] ++
    out (api.Server.load.sim δ.d zeroSim cx.s.id (zeros 0#u8 num(3 * digestBytes + 3)).deref) l

/-- Exporting and loading the evaluation key. -/
noncomputable def exported : Trace :=
  out (api.Server.evaluation_key.sim (server₀ cx P)) [] ++
    out (api.Evaluator.load.sim cx.s.id (zeros 0#u8 (num(2 + digestBytes) + num(fpBytes) * (P.e + 1))).deref) (loadEk P)

/-- The words `w` are those of KeyGen and, if it succeeds, of loading the key. -/
noncomputable def generated (twice : Bool) (w : Tape) : Trace :=
  let l := rest (keygen.generate.sim δ.d zeroSim cx (.repeat _ 0#u64)) w
  let g := w.take (w.length - l.length)
  (if twice then out (api.Server.from_seed.sim δ.d zeroSim cx.s.id (.repeat _ 0#u8))
      (g ++ g ++ if l = [] then [] else [1] :: l)
    else out (api.Server.generate.sim δ.d zeroSim cx.s.id (.repeat _ 0#u8)) w) ++
  if l = [] then [] else reload cx P l

/-- The words `w` are those of loading the key, of KeyGen and of loading the evaluation key; `v` is
the result and the trace of validating `pk`. -/
noncomputable def kept (pk : Str) (r : Array U8 num(digestBytes + 1)#usize)
    (v : core.result.Result api.PublicKey error.ApiError × Trace) (w : Tape) : Trace :=
  let g := rest (api.Server.load.sim δ.d zeroSim cx.s.id (zeros 0#u8 num(3 * digestBytes + 3)).deref) w
  reload cx P w ++ exported cx P ++
    out (api.Server.public_key.given (Sim.given v.1 v.2) δ.d zeroSim (server₀ cx P))
      (g.take (g.length - (loadEk P).length) ++ [[1], pk.val.map (·.val), r.val.map (·.val)] ++ pubs v.2)

def returned (t : Trace) : Leak.Shown → Seen := fun _ => some (true, t)
def blank (n : ℕ) : Bytes := List.replicate n 0

/-- Parses the reference `r` and continues with `f`. -/
noncomputable def parsed (r : Str) (f : Array U8 num(digestBytes + 1)#usize → Asking Trace) : Asking Trace :=
  match value (api.parse_ref r) with
  | some (.Ok q) => (api.parse_ref.tr r ++ ·) <$> f q
  | _ => pure (api.parse_ref.tr r)

def traceOf {α : Type} (w : Asking (Option (α × Trace))) : Asking Trace := (·.elim [] (·.2)) <$> w

/-- `lo` and `hi` bound the length of a request; a check makes at most `c` hash calls, or `8 c` for a key. -/
noncomputable def complete (lo hi c : ℕ) (twice : Bool) :
    View → Comp Bytes (RB Bytes Block) (Leak.Shown → Seen)
  | .keyGen => pure fun l => some (true, generated cx P twice l.2)
  | .value t n => pure fun l => some (true, (on₂ (fun t x =>
      out (api.Server.evaluate.sim δ.d zeroSim (server₀ cx P) x t) l.2) (blank t) (blank n)).getD [])
  | .check t n m => pure fun l => some (true, ((slice (blank t)).bind fun t => on₂ (fun x y => exported cx P ++
      out (api.Evaluator.verify.sim δ.d zeroSim ⟨cx, ek₀ P⟩ x t y) l.2) (blank n) (blank m)).getD [])
  | .blind t lens => pure fun l => match slice (blank t), vecs (lens.map blank) with
    | some t, some xs => some (l.1 == 0,
        out (api.PublicKey.blind.sim δ.d zeroSim ⟨cx, key₀ cx P⟩ xs t (.repeat _ 0#u8)) l.2)
    | _, _ => some (true, [])
  | .finalize m r => pure fun l => some (true, (slice r).elim [] fun r =>
      out (api.PublicKey.finalize.sim δ.d zeroSim ⟨cx, key₀ cx P⟩ (session₀ cx P m) r) l.2)
  | .request pk t r => match slice pk, slice t, slice r with
    | some pk, some t, some r =>
      if lo ≤ r.length ∧ r.length ≤ hi then (fun o => returned (o.elim [] fun v =>
        out (api.Server.blind_evaluate.given (Sim.given v.1 v.2) δ.d zeroSim (server₀ cx P) r t)
          ([[0]] ++ pubs v.2 ++ [[0], [1]]))) <$> seeRequest cx pk t r c
      else pure (returned (api.Server.blind_evaluate.tr δ.d (server₀ cx P) r t))
    | _, _, _ => pure (returned [])
  | .load (.full pk none) => (slice pk).elim (pure (returned [])) fun pk =>
      returned <$> traceOf (seeAny cx.s.id pk (c * 8))
  | .load (.full pk (some r)) => match slice pk, slice r with
    | some pk, some r => returned <$> parsed r fun q => traceOf (seeFull cx.s.id pk q (c * 8))
    | _, _ => pure (returned [])
  | .load (.short sh r) => match slice sh, slice r with
    | some sh, some r => returned <$> parsed r fun q => traceOf (seeShort cx.s.id sh q (c * 8))
    | _, _ => pure (returned [])
  | .upkeep pk r => match slice pk, (slice r).bind fun r => value (api.parse_ref r) with
    | some pk, some (.Ok q) => (fun o l => some (true, o.elim [] fun v => kept cx P pk q v l.2)) <$>
        seeFull cx.s.id pk q (c * 8)
    | _, _ => pure (returned [])

end Sylvanite.Impl.Code
