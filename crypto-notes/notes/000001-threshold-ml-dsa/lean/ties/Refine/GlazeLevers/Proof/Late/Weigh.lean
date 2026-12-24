import Refine.GlazeLevers.Proof.Late.Take
/-! # Weigh -/
noncomputable section
namespace Refine.GlazeLevers.Late
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store check_eq
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open GlazeLasting.Late
open Common (Bytes)
open Glaze (F Four Runs Words64 Holds Canon Small Vec cshake fp fourOf ip text strs two)
open GlazeJoined (Words Fours Digest Key cut packF unpackF keyOf setting Setting)
open GlazeJoined.Sign (rb slice_range slice_from slice_to vec_range vec_full array_to vec_at vec_mut vec_at' at_map HEAD_val LINK_val le_two two_at four_list four_val
  mapM_snoc mapM_none branch_ok branch_err gd kd zd zn)
open glaze_proof.field (Fp)
open _root_.Refine.GlazeLevers.Sign
open GlazeLasting.Sign (View Asked Taken Run Premises orElse after keep readCall)
open glaze_lasting.error (Abort)
open _root_.Refine.GlazeLasting.Relation (Short)
open GlazeSamples.Score (input InputOk)
open Strings (front)
open MoulinUnaided.Wire (Holding)
attribute [local irreducible] Glaze.Runs
set_option linter.unusedSectionVars false

variable [Ext] [Early.Laws] [Strings.Laws] [Pool.Starts] [Lanes.Laws] (w64 : Words64) {Γ : Setting} {κ : Key} {p : sign.Pool} {P : Pool} (h : PoolIs Γ κ p P)
include w64 h
theorem count_le : P.count ≤ 455 := by have := h.run.good.squares_le; unfold Pool.count; omega
theorem sums_bytes_spec : sign.steps.Pool.sums_bytes p ⦃ r => r.val = P.sumsBytes ∧ r.val ≤ 2503 ⦄ := by
  have := count_le w64 h
  unfold sign.steps.Pool.sums_bytes
  refine spec_bind (Lanes.Laws.count h.run.1.request.layout) fun n en => spec_mono (fp_bytes_spec n (by unfold Pool.count at this; omega)) fun r er => ?_
  unfold Pool.sumsBytes
  rw [er, en]; exact ⟨rfl, by unfold Pool.count at this; omega⟩
theorem read_sums_spec {b c C} (hc : CalledIs Γ P.run.ask.L b c C) (x y : Slice U8) (hx : x.val.length = 22 * P.run.size) (hy : y.val.length < 2 ^ 32) :
    sign.steps.Pool.read_sums p c x y ⦃ r => Alike (fun a z => (a.1.val.map fourOf = z.1 ∧ z.1.length = Γ.signers ∧ ∀ v ∈ a.1.val, Words v.val) ∧
      Holding a.2.val z.2 ∧ z.2.length = 5 * P.run.ask.L.squares) r (P.readSums C (bytes x.val) (bytes y.val)) ⦄ := by
  have w := w64.max
  have cl := count_le w64 h
  obtain ⟨s1, s2, -, s4⟩ := size_eq h
  obtain ⟨p1, p2⟩ := place_eq h
  unfold sign.steps.Pool.read_sums Pool.readSums
  refine spec_bind (read_links_spec w64 x _ ⟨s4, hx⟩) fun o ⟨e1, h1⟩ => ?_
  rw [← e1]
  cases o with
  | none => simp only [core.option.Option.ok_or, bind_tc_ok, branch_err, residual]; exact (spec_ok _).2 rfl
  | some v =>
  obtain ⟨l1, w1⟩ := h1 v rfl
  simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok, Option.map_some, else_some, ok_bind, lift]
  refine spec_bind (Lanes.Laws.count h.run.1.request.layout) fun n en => spec_bind (MoulinUnaided.Wire.vector_values n) fun f ef => ?_
  have en : n.val = P.count := en
  have ff : MoulinUnaided.Wire.formsOf (Array.make 1#usize [f]).to_slice.val = [.mod Moulin.P P.count] := by simp [MoulinUnaided.Wire.formsOf, ef, en]
  have fl : (MoulinUnaided.Wire.Form.mod Moulin.P P.count).len = (44 * P.count + 7) / 8 := by
    simp [MoulinUnaided.Wire.Form.len, MoulinUnaided.Wire.Form.mod, MoulinUnaided.Wire.clog_p, Nat.mul_comm]
  refine spec_bind (MoulinUnaided.Wire.fits_spec (by
    rw [ff]; intro f hf; rw [List.mem_singleton.1 hf]
    simp only [MoulinUnaided.Wire.Form.Fine, MoulinUnaided.Wire.Form.mod, MoulinUnaided.Wire.clog_p, Moulin.P]; omega) (by rw [ff]; simp [MoulinUnaided.Wire.len, fl]; omega) y)
    fun c1 e2 => ?_
  rw [ff] at e2
  rw [check_eq]
  cases c1 with
  | false => rw [need_neg fun c => by simpa using e2.2 c]; simp only [Bool.false_eq_true, if_false, bind_tc_ok, branch_err, residual]; exact (spec_ok _).2 rfl
  | true =>
  have ft := e2.1 rfl
  rw [need_pos ft, ok_bind]
  simp only [if_true, bind_tc_ok, branch_ok]
  refine spec_bind (vec_at _ _ (by omega)) fun a ea => spec_bind (fours_eq a c.link (w1 _ (ea ▸ List.getElem_mem _)) hc.link.1) fun c2 e3 => ?_
  rw [hc.link.2, ea, ← at_map fourOf _ (by omega), p1] at e3
  rw [check_eq]
  cases c2 with
  | false => rw [need_neg fun c => by simpa using e3.2 c]; simp only [Bool.false_eq_true, if_false, bind_tc_ok, branch_err, residual]; exact (spec_ok _).2 rfl
  | true =>
  rw [need_pos (e3.1 rfl), ok_bind]
  simp only [if_true, bind_tc_ok, branch_ok]
  refine spec_bind (MoulinUnaided.Wire.read_into_p y (v := []) rfl (by omega) (by simp)) fun u eu => (spec_ok _).2 ⟨⟨rfl, by simp [l1, s2], w1⟩, eu, ?_⟩
  have := ft.1
  simp only [MoulinUnaided.Wire.len, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fl] at this
  simp only [MoulinUnaided.Wire.readMod, MoulinUnaided.Wire.unpack, List.length_map, List.length_ofFn, MoulinUnaided.Wire.clog_p, this, Pool.count]
  omega

omit w64 in
theorem with_session {s σ σ'} (e : P.run.session = some σ) (hs : SessionIs s σ') (k : Check.Keeps σ σ') :
    PoolIs Γ κ { p with run := { p.run with session := some s } } { P with run := { P.run with session := some σ' } } :=
  { h with run := h.run.session e hs ⟨k.2.1, k.1, k.2.2.1, k.2.2.2.2.2⟩ }

variable {C : Check.Fns} [Check.Laws C] {L : glaze_lasting_samples.store.Loaded} {l : Loaded}
theorem weighed_runs (hL : IsLoaded L l) (on : P.run.On l) (b : Usize) (hb : b.val < P.run.ask.L.blocks) (rcd : P.run.ready[b.val]! ≠ none)
    {c X} (hc : CalledIs Γ P.run.ask.L b.val c X) (links : Slice Fours) (hl : links.val.length = Γ.signers ∧ ∀ v ∈ links.val, Words v.val) (sums : Slice U64) {df}
    (hs : Holding sums.val df ∧ df.length = 5 * P.run.ask.L.squares) (vw : Digest) :
    Runs (sign.steps.Pool.weighed p L b c links sums vw) (P.weighing cshake C Γ l b.val X (links.val.map fourOf) df (bytes vw.val)).run fun r y =>
      Alike (fun a z => Check.CallIs P.run.size a.1 z.1 ∧ text a.2 = z.2.1 ∧ a.2.val.length < 2 ^ 20 ∧ PoolIs Γ κ r.2 z.2.2 ∧ z.2.2.state = P.state ∧
        z.2.2.run.ask = P.run.ask ∧ z.2.2.run.ready = P.run.ready ∧ z.2.2.run.On l) r.1 y ∧ ∀ e, y = .error e → r.2 = p := by
  have w := w64.max
  have ts := tossed_of h.run.2 rcd
  obtain ⟨s1, s2, s3, s4⟩ := size_eq h
  obtain ⟨c1, c2⟩ := coin_lt h hb hc.numbers.2.1
  obtain ⟨s, σ, es, eσ, hσ, pl, sz, ho⟩ := session_at h ts
  unfold sign.steps.Pool.weighed Pool.weighing
  refine rb (Early.Laws.toss h) fun r et => ?_
  rw [← et]
  cases r with
  | Err e => simp only [outcome, branch_err, residual, bind_tc_ok, lift_error, run_throw]; exact Glaze.Runs.ok ⟨rfl, fun _ _ => rfl⟩
  | Ok toss =>
  rw [show orElse P.run.session Abort.State = .ok σ by rw [eσ]; rfl]
  simp only [outcome, branch_ok, bind_tc_ok, lift_ok, run_option]
  refine rb (Usize.mul_spec (by scalar_tac)) fun n en => rb (sum_links links n (by simpa using en) hl.2) fun lk ⟨w1, e1⟩ => ?_
  rw [← hc.numbers.1, ← per_eq h] at c1 ⊢
  refine rb (Usize.mul_spec (by scalar_tac)) fun a0 e0 => rb (Usize.add_spec (by scalar_tac)) fun a ea => ?_
  rw [← e0, ← ea]
  refine Glaze.Runs.bind (Strings.Laws.lambda toss a) fun lam _ _ ⟨e2, w2⟩ => rb (back_spec lam w2) fun x ex => rb (back_spec lk w1) fun y ey =>
    rb (Lanes.Laws.claims x y h.run.1.request.layout hc.lanes.1 (deref_val p.run.spare ▸ h.run.1.spare) (h.run.2.spare (h.run.2.chained rcd).1) hs.1 hs.2 ex ey) fun cl ecl => ?_
  rw [es, ← e2, ← e1, ← hc.numbers.2.2]
  refine try_run (Check.Laws.check c.group cl.deref vw hσ hL (ho l on) (by rwa [deref_val]) (Lanes.claims_few h.run.good hc.lanes.1.fits ..)) ?_ ?_
  · rintro ⟨r, s'⟩ ⟨⟨k, out⟩, σ'⟩ ⟨q, -⟩
    obtain ⟨a, rfl, q1, q2, q3, q4, q5⟩ := alike_ok q
    refine Glaze.Runs.ok ⟨⟨sz ▸ q1, q2, ?_, with_session h eσ q4 q5, rfl, rfl, rfl, on.1, fun _ => on.2 (by simp [eσ])⟩, nofun⟩
    rw [← bytes_length, q2, q3]; omega
  · rintro ⟨r, s'⟩ e ⟨q, k⟩
    obtain rfl : s' = s := k e rfl
    exact Glaze.Runs.ok ⟨alike_error q ▸ rfl, fun _ _ => by rw [← es]⟩

omit [Check.Laws C] in
/-- The block that the head names is spent, if it stands in the state that the step asks. -/
theorem spending (b : Usize) (hb : b.val < P.state.length) (late : P.state[b.val]!.Late) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice sign.Block) p.state b ⦃ x back => x = p.state.val[b.val]'((state_lt h).1.1 hb) ∧
      PoolIs Γ κ { p with state := back .Spent } (P.put b.val .spent) ∧ (back .Spent).val = p.state.val.set b.val .Spent ⦄ :=
  spec_mono (vec_mut _ b ((state_lt h).1.1 hb)) fun ⟨_, _⟩ ⟨e, hv⟩ =>
    ⟨e, put h _ _ _ _ (hv _) trivial (tossed_of h.run.2 (record_of h hb late)) nofun, hv _⟩

theorem weigh_runs (_ : P.waiting = none) (hL : IsLoaded L l) (on : P.run.On l) (msg : Slice U8) (_ : msg.length < 2 ^ 32) :
    Runs (sign.steps.Pool.weigh p L msg) (P.weigh cshake C Γ l (bytes msg.val)) fun r y => Gave Γ κ r y ∧ y.2.run.On l := by
  have w := w64.max
  have hH := HEAD_val
  have hK := LINK_val
  obtain ⟨s1, s2, s3, s4⟩ := size_eq h
  unfold sign.steps.Pool.weigh Pool.weigh
  refine on_block h (fun e he => ?_) fun b he hb => ?_
  · simp only [he, branch_err, residual, bind_tc_ok, error_bind]; exact Glaze.Runs.ok ⟨⟨rfl, h⟩, on⟩
  simp only [he, branch_ok, bind_tc_ok, ok_bind]
  have hb' := (state_lt h).1.1 hb
  refine rb (vec_at _ b hb') fun y ey => ?_
  have gx := h.state b.val hb'
  have sp := spending w64 h b hb
  have rc := record_of h hb
  rw [← ey] at gx sp
  generalize P.state[b.val]! = Y at gx sp rc
  cases y <;> cases Y <;> try exact gx.elim
  all_goals simp only [bind_tc_ok, check_eq, Bool.false_eq_true, if_false, if_true, branch_err, branch_ok, residual]
  all_goals try exact Glaze.Runs.ok ⟨⟨rfl, h⟩, on⟩
  rename_i c X
  refine rb (sp trivial) ?_
  rintro ⟨_, back⟩ ⟨rfl, G, -⟩
  have no (e) : Runs (ok ((.Err e : core.result.Result (Vec U8) Abort), { p with state := back .Spent })) (some (.error e, P.put b.val .spent))
    fun r y => Gave Γ κ r y ∧ y.2.run.On l := Glaze.Runs.ok ⟨⟨rfl, G⟩, on⟩
  show Runs _ (keep _ _) _
  simp only [uncurry_apply_pair, core.mem.replace, bind_tc_ok, lift]
  refine rb (Usize.mul_spec (by rw [hK]; scalar_tac)) fun a ea => rb (Usize.add_spec (by rw [ea, hK]; scalar_tac)) fun e ee => rb (sums_bytes_spec w64 G) fun n ⟨en, ln⟩ => ?_
  have ee : e.val = 12 + 22 * P.run.size := by rw [ee, ea, hK, hH, ← s1]; simp
  refine rb (Usize.add_spec (by scalar_tac)) fun z ez => ?_
  by_cases c1 : msg.len = z
  swap
  · rw [need_neg fun c => c1 (UScalar.eq_of_val_eq (by rw [ez, ee, en]; rw [bytes_length] at c; exact (Slice.len_val msg).trans c)), lift_error, keep_throw]
    simp only [c1, decide_false, Bool.false_eq_true, if_false, bind_tc_ok, branch_err, residual]; exact no _
  have lm : msg.val.length = e.val + n.val := by rw [← ez, ← c1]; simp
  rw [need_pos (by rw [bytes_length, lm, ee, en]; rfl), lift_ok]
  simp only [c1, decide_true, if_true, bind_tc_ok, branch_ok]
  refine rb (slice_range msg _ e (by omega)) fun s es => rb (slice_from msg e (by omega)) fun t et => ?_
  have ls : s.val.length = 22 * P.run.size := by simp [es]; omega
  have bs : ((bytes msg.val).drop 12).take (22 * P.run.size) = bytes s.val := by rw [es, bytes_take, bytes_drop, hH, ee]; simp
  have bt : (bytes msg.val).drop (12 + 22 * P.run.size) = bytes t.val := by rw [et, bytes_drop, ee]
  rw [bs, bt]
  refine rb (read_sums_spec w64 G gx s t ls (by simp [et]; omega)) fun r hr => ?_
  change Alike _ r (P.readSums _ _ _) at hr
  cases e1 : P.readSums X (bytes s.val) (bytes t.val) with
  | error x => rw [e1] at hr; rw [alike_error hr, lift_error, keep_throw]; simp only [branch_err, bind_tc_ok, residual]; exact no _
  | ok x =>
  rw [e1] at hr
  obtain ⟨x1, x2⟩ := x
  obtain ⟨⟨links, sums⟩, rfl, ⟨rfl, k2, k3⟩, k4⟩ := alike_ok hr
  simp only [lift_ok, branch_ok, bind_tc_ok]
  refine rb (slice_range msg _ e (by omega)) fun s' es' => rb (slice_from msg e (by omega)) fun t' et' =>
    rb (Strings.Laws.secondView _ s' _ t' (by simp [es']; omega) (by simp) (by simp [et']; omega)) fun d ed => ?_
  rw [es', et', ← es, ← et, gx.strings.2.2] at ed
  rw [show Strings.secondView cshake X.first (bytes s.val) [] (bytes t.val) = bytes d.val from ed.symm]
  have wr := weighed_runs w64 G hL on b ((state_lt h).2.1 hb) (rc trivial) gx links.deref (by simpa using ⟨by simpa using k2, k3⟩) sums.deref (by simpa using k4) d
  rw [deref_val] at wr
  refine try_keep wr ?_ ?_
  · rintro ⟨r, q⟩ ⟨k, out, Q⟩ ⟨v, -⟩
    obtain ⟨⟨kk, o⟩, rfl, v1, v2, -, v4, v5, v6, v7, v8⟩ := alike_ok v
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine rb (vec_mut _ b ((state_lt v4).1.1 (by rw [show Q.state = _ from v5]; simpa [Pool.put] using hb))) ?_
    rintro ⟨_, back'⟩ ⟨-, hv⟩
    exact Glaze.Runs.ok ⟨⟨congrArg Except.ok v2, put v4 _ _ _ _ (hv _) (v6 ▸ ⟨⟨gx, rfl, rfl, k2, k3⟩, v1⟩)
      (tossed_of v4.run.2 (v7 ▸ rc trivial)) fun _ => v7 ▸ rc trivial⟩, v8⟩
  · rintro ⟨r, q⟩ x ⟨v, k⟩
    obtain rfl : q = _ := k x rfl
    obtain rfl : r = _ := alike_error v
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual]; exact no _

end Refine.GlazeLevers.Late
