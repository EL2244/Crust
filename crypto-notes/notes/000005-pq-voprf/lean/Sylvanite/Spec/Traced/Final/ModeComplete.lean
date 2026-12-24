import Sylvanite.Spec.Traced.Final.Complete
import Sylvanite.Spec.Traced.Final.Mode
/-! `complete` for the calls of Spec/Traced/Final/Mode.lean. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl.Code
open Final Bridge Leak Leak.Of.sylvanite_core
variable [δ : Dict] (cx : params_ctx.Ctx) (P : Params)
attribute [local instance] zeroHash

/-- What follows `kept`: the check of the public key and the second way of making the key. -/
noncomputable def again (pk : Str) (r : Array U8 num(digestBytes + 1)#usize)
    (v : core.result.Result api.PublicKey error.ApiError × Trace) (w : Tape) : Trace :=
  let g := rest (api.Server.load.sim δ.d zeroSim cx.s.id (zeros 0#u8 num(3 * digestBytes + 3)).deref) w
  let shown := [r.val.map (·.val)] ++ pubs v.2
  out (api.Server.check_public_key.given (Sim.given v.1 v.2) δ.d zeroSim (server₀ cx P) pk) shown ++
    (out (api.Server.key_ref.sim (server₀ cx P)) [] ++
      (Tr.call (out (api.Server.generate.sim δ.d zeroSim cx.s.id (.repeat _ 0#u8))
          (g.take (g.length - (loadEk P).length) ++ w.take (w.length - g.length))) ++
        Tr.arm 0 (Tr.call (out (api.expecting.given (Sim.given v.1 v.2) δ.d zeroSim (server₀ cx P) ⟨pk⟩ r)
          ([[1], pk.val.map (·.val)] ++ shown)))))

noncomputable def completeIn (lo hi c : ℕ) (m : Mode) :
    View → Comp Bytes (RB Bytes Block) (Leak.Shown → Seen)
  | .keyGen => pure fun l => some (true, generated cx P m.twice l.2 ++
      if rest (keygen.generate.sim δ.d zeroSim cx (.repeat _ 0#u64)) l.2 = [] ∨ m.check then []
      else api.Server.skip_fault_check.tr (server₀ cx P))
  | .value t n => if m.exported then pure fun l => some (true, (on₂ (fun t x => exported cx P ++
        out (api.Evaluator.evaluate.sim δ.d zeroSim ⟨cx, ek₀ P⟩ x t) l.2) (blank t) (blank n)).getD [])
      else complete cx P lo hi c m.twice (.value t n)
  | .blind t lens => if !m.guard then complete cx P lo hi c m.twice (.blind t lens) else pure fun l => match slice (blank t), vecs (lens.map blank) with
    | some t, some xs =>
      let k : api.PublicKey := ⟨cx, key₀ cx P⟩
      some (l.1 == 0, Tr.seq (api.PublicKey.inputs_ok.tr k xs.len (longest xs))
        (k.inputs_ok xs.len (longest xs)) fun b =>
          if b then out (api.PublicKey.blind.sim δ.d zeroSim k xs t (.repeat _ 0#u8)) l.2 else [])
    | _, _ => some (true, [])
  | .finalize s r => if m.one ∧ cx.s.n_main.val = 1 then pure fun l => some (true, (slice r).elim [] fun r =>
        out (api.PublicKey.finalize_one.sim δ.d zeroSim ⟨cx, key₀ cx P⟩ (session₀ cx P s) r) l.2)
      else complete cx P lo hi c m.twice (.finalize s r)
  | .request pk t r => match slice pk, slice t, slice r with
    | some pk, some t, some r =>
      if lo ≤ r.length ∧ r.length ≤ hi then (fun o => returned (o.elim [] fun v =>
        out (api.Server.blind_evaluate.given (Sim.given v.1 v.2) δ.d zeroSim
          { server₀ cx P with check := m.check } r t)
            ((if m.check then [[0]] else []) ++ pubs v.2 ++ [[0], [1]]))) <$> seeRequest cx pk t r c
      else pure (returned (api.Server.blind_evaluate.tr δ.d (server₀ cx P) r t))
    | _, _, _ => pure (returned [])
  | .upkeep pk r => match slice pk, (slice r).bind fun r => value (api.parse_ref r) with
    | some pk, some (.Ok q) => (fun o l => some (true, o.elim [] fun v =>
        kept cx P pk q v l.2 ++ again cx P pk q v l.2)) <$> seeFull cx.s.id pk q (c * 8)
    | _, _ => pure (returned [])
  | v => complete cx P lo hi c m.twice v

end Sylvanite.Impl.Code
