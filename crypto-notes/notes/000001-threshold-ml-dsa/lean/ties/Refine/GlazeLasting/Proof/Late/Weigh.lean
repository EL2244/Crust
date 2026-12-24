import Refine.GlazeLasting.Proof.Late.Take
/-! # Weigh, Call toss, Open and the column tests -/
noncomputable section
namespace Refine.GlazeLasting.Late
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open Fips204 (R)
open Glaze (F Four Flow Runs Words64 Holds Canon Small Vec cshake fp fourOf ip text strs stream digest two setOf)
open GlazeJoined (Words Fours Digest cut zeros packF unpackF setting Setting)
open GlazeJoined.Sign (rb slice_range slice_from slice_to vec_range vec_full array_to vec_at vec_mut vec_at' at_map HEAD_val LINK_val le_two two_at four_list four_val
  mapM_snoc mapM_none frames frames_succ frames_none piece branch_ok branch_err gd kd zd zn)
open glaze_proof.field (Fp)
attribute [local irreducible] Glaze.Runs
set_option linter.unusedSectionVars false
open Sign
open glaze_lasting.error (Abort)
open GlazeJoined (Key keyOf)
open _root_.Refine.GlazeLasting.Relation (input InputOk Short)
open Strings (front)
open MoulinUnaided.Wire (Holding)

theorem fours_eq (a b : Fours) (ha : Words a.val) (hb : Words b.val) :
    core.array.equality.PartialEqArray.eq glaze_proof.field.Fp.Insts.CoreCmpPartialEqFp a b ⦃ r => r = true ↔ fourOf a = fourOf b ⦄ := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec glaze_proof.field.Fp.Insts.CoreCmpPartialEqFp a.to_slice b.to_slice
    fun x y => by simp [core.cmp.PartialEq.ne.default, glaze_proof.field.Fp.Insts.CoreCmpPartialEqFp.eq])
  rw [show core.array.equality.PartialEqArray.eq glaze_proof.field.Fp.Insts.CoreCmpPartialEqFp a b = ok r by
    rw [← e]; simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq], spec_ok, h]
  refine ⟨fun e => by rw [Std.Array.ext a b (by simpa using congrArg Slice.val e)], fun e => ?_⟩
  have := congrArg List.ofFn e
  rw [four_list, four_list] at this
  rw [Std.Array.ext a b (List.ext_getElem (by simp) fun i h1 h2 => (Glaze.fp_inj (ha _ (List.getElem_mem _)) (hb _ (List.getElem_mem _))).1
    (by simpa using List.getElem_of_eq this (show i < _ by simpa using h1)))]

variable [Ext] [Early.Laws] [Strings.Laws] [Pool.Starts] {O : Relation.Fns} [Lanes.Laws] (w64 : Words64) {Γ : Setting} {κ : Key} {p : sign.Pool} {P : Pool O.Part} (h : PoolIs O Γ κ p P)
include w64 h
theorem count_le : P.count ≤ 455 := by have := (fits h).squares_le; unfold Pool.count; omega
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
theorem session_at (ts : P.run.toss ≠ none) : ∃ s σ, p.run.session = some s ∧ P.run.session = some σ ∧ SessionIs s σ ∧ σ.plan = P.run.ask.plan ∧
    σ.size = P.run.size ∧ ∀ l, P.run.On l → σ.On l := by
  obtain ⟨σ, m, e1, e2, e3, e4⟩ := (seeded h.run.2 ts).session
  have rs := h.run.1.session
  rw [m] at rs
  obtain ⟨s, es, hs⟩ : ∃ s, p.run.session = some s ∧ SessionIs s σ := by revert rs; cases p.run.session <;> simp
  exact ⟨s, σ, es, m, hs, e1, congrArg List.length e2, fun l o _ => by rw [Pairs.party, e2, e3]; exact o.2 (by simp [show P.run.session = _ from m])⟩
omit w64 in
theorem with_session {s σ σ'} (e : P.run.session = some σ) (t : P.run.record ≠ none) (wt : P.waiting = none) (hs : SessionIs s σ') (k : Check.Keeps σ σ') :
    PoolIs O Γ κ { p with run := { p.run with session := some s } } { P with run := { P.run with session := some σ' } } :=
  { h with run := session_set h.run e t hs k, turn := by simp only [wt]; exact fun c => absurd c t
           stage := fun _ τ m => by cases m; rw [k.2.2.2.2]; exact h.stage t σ e }

variable {C : Check.Fns} [Check.Laws C] {L : store.Loaded} {l : Loaded}
theorem weighed_runs (wt : P.waiting = none) (hL : IsLoaded L l) (on : P.run.On l) (b : Usize) (hb : b.val < P.run.ask.L.blocks) (rcd : P.run.record ≠ none)
    {c X} (hc : CalledIs Γ P.run.ask.L b.val c X) (links : Slice Fours) (hl : links.val.length = Γ.signers ∧ ∀ v ∈ links.val, Words v.val) (sums : Slice U64) {df}
    (hs : Holding sums.val df ∧ df.length = 5 * P.run.ask.L.squares) (vw : Digest) :
    Runs (sign.steps.Pool.weighed p L b c links sums vw) (P.weighing cshake C Γ l b.val X (links.val.map fourOf) df (bytes vw.val)).run fun r y =>
      Alike (fun a z => Check.CallIs P.run.ask.plan a.1 z.1 ∧ text a.2 = z.2.1 ∧ a.2.val.length < 2 ^ 20 ∧ PoolIs O Γ κ r.2 z.2.2 ∧ z.2.2.state = P.state ∧
        z.2.2.run.ask = P.run.ask ∧ z.2.2.run.record = P.run.record ∧ z.2.2.run.On l) r.1 y ∧ ∀ e, y = .error e → r.2 = p := by
  have w := w64.max
  have ts := tossed_of h.run.2 rcd
  obtain ⟨s1, s2, s3, s4⟩ := size_eq h
  obtain ⟨c1, c2⟩ := coin_lt h hb hc.numbers.2.1
  obtain ⟨s, σ, es, eσ, hσ, pl, sz, ho⟩ := session_at h ts
  obtain ⟨ρ, eρ⟩ := Option.ne_none_iff_exists'.1 rcd
  have rr := h.run.1.record
  rw [eρ] at rr
  obtain ⟨rc, er, hρ⟩ : ∃ rc, p.run.record = some rc ∧ RecordIs rc P.run.ask.L ρ := by revert rr; cases p.run.record <;> simp
  unfold sign.steps.Pool.weighed Pool.weighing
  refine rb (Early.Laws.toss h) fun r et => ?_
  rw [← et]
  cases r with
  | Err e => simp only [outcome, branch_err, residual, bind_tc_ok, lift_error, run_throw]; exact Glaze.Runs.ok ⟨rfl, fun _ _ => rfl⟩
  | Ok toss =>
  rw [show orElse P.run.record Abort.State = .ok ρ by rw [eρ]; rfl, show orElse P.run.session Abort.State = .ok σ by rw [eσ]; rfl]
  simp only [outcome, branch_ok, bind_tc_ok, lift_ok, run_option, core.option.Option.as_ref]
  refine rb (Usize.mul_spec (by scalar_tac)) fun n en => rb (sum_links links n (by simpa using en) hl.2) fun lk ⟨w1, e1⟩ => ?_
  rw [show core.option.Option.ok_or p.run.record Abort.State = ok (.Ok rc) by rw [er]; rfl]
  simp only [bind_tc_ok, branch_ok]
  rw [← hc.numbers.1, ← per_eq h] at c1 ⊢
  refine rb (Usize.mul_spec (by scalar_tac)) fun a0 e0 => rb (Usize.add_spec (by scalar_tac)) fun a ea => ?_
  rw [← e0, ← ea]
  refine Glaze.Runs.bind (Strings.Laws.lambda toss a) fun lam _ _ ⟨e2, w2⟩ => rb (back_spec lam w2) fun x ex => rb (back_spec lk w1) fun y ey =>
    rb (Lanes.Laws.claims x y h.run.1.request.layout hc.lanes.1 hρ hs.1 hs.2 ex ey) fun cl ecl => ?_
  rw [es, ← e2, ← e1, ← hc.numbers.2.2]
  refine try_run (Check.Laws.check c.group cl.deref vw hσ hL (ho l on) (by rwa [deref_val]) (Lanes.claims_few _ _ (fits h) ..)) ?_ ?_
  · rintro ⟨r, s'⟩ ⟨⟨k, out⟩, σ'⟩ ⟨q, -⟩
    obtain ⟨a, rfl, q1, q2, q3, q4, q5⟩ := alike_ok q
    refine Glaze.Runs.ok ⟨⟨pl ▸ q1, q2, ?_, with_session h eσ rcd wt q4 q5, rfl, rfl, rfl, on.1, fun _ => on.2 (by simp [eσ])⟩, nofun⟩
    have f := hσ.fine.plan.2.2.2.2
    have : Check.size σ.plan.lanes ≤ 1202 := by rcases f with f | f <;> rw [f] <;> decide
    have := Nat.mul_le_mul (show σ.size - 1 ≤ 31 by omega) this
    rw [← bytes_length, q2, q3]; omega
  · rintro ⟨r, s'⟩ e ⟨q, k⟩
    obtain rfl : s' = s := k e rfl
    exact Glaze.Runs.ok ⟨alike_error q ▸ rfl, fun _ _ => by rw [← es]⟩

omit [Check.Laws C] in
/-- The block that the head names is spent, if it stands in the state that the step asks. -/
theorem spending (b : Usize) (hb : b.val < P.state.length) (late : P.state[b.val]!.Late) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice sign.Block) p.state b ⦃ x back => x = p.state.val[b.val]'((state_lt h).1.1 hb) ∧
      PoolIs O Γ κ { p with state := back .Spent } (P.put b.val .spent) ∧ (back .Spent).val = p.state.val.set b.val .Spent ⦄ :=
  spec_mono (vec_mut _ b ((state_lt h).1.1 hb)) fun ⟨_, _⟩ ⟨e, hv⟩ =>
    ⟨e, put h _ _ _ _ (hv _) trivial (tossed_of h.run.2 (record_of h hb late)) nofun, hv _⟩

theorem weigh_runs (wt : P.waiting = none) (hL : IsLoaded L l) (on : P.run.On l) (msg : Slice U8) (_ : msg.length < 2 ^ 32) :
    Runs (sign.steps.Pool.weigh p L msg) (P.weigh cshake C Γ l (bytes msg.val)) fun r y => Gave O Γ κ r y ∧ y.2.run.On l := by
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
    fun r y => Gave O Γ κ r y ∧ y.2.run.On l := Glaze.Runs.ok ⟨⟨rfl, G⟩, on⟩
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
  have wr := weighed_runs w64 G wt hL on b ((state_lt h).2.1 hb) (rc trivial) gx links.deref (by simpa using ⟨by simpa using k2, k3⟩) sums.deref (by simpa using k4) d
  rw [deref_val] at wr
  refine try_keep wr ?_ ?_
  · rintro ⟨r, q⟩ ⟨k, out, Q⟩ ⟨v, -⟩
    obtain ⟨⟨kk, o⟩, rfl, v1, v2, -, v4, v5, v6, v7, v8⟩ := alike_ok v
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine rb (vec_mut _ b ((state_lt v4).1.1 (by rw [show Q.state = _ from v5]; simpa [Pool.put] using hb))) ?_
    rintro ⟨_, back'⟩ ⟨-, hv⟩
    exact Glaze.Runs.ok ⟨⟨congrArg Except.ok v2, put v4 _ _ _ _ (hv _) (v6 ▸ ⟨⟨gx, ⟨rfl, rfl, k2, k3⟩, .none⟩, v1, nofun⟩)
      (tossed_of v4.run.2 (v7 ▸ rc trivial)) fun _ => v7 ▸ rc trivial⟩, v8⟩
  · rintro ⟨r, q⟩ x ⟨v, k⟩
    obtain rfl : q = _ := k x rfl
    obtain rfl : r = _ := alike_error v
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual]; exact no _

theorem test_runs [Check.Sized] (wt : P.waiting = none) (hL : IsLoaded L l) (on : P.run.On l) (b : Usize) (hb : b.val < P.state.length) (ts : P.run.toss ≠ none)
    (msg : Slice U8) (hm : msg.length < 2 ^ 32) : Runs (sign.steps.Pool.test p L b msg) (P.test C l b.val (bytes msg.val)) fun r y =>
      Alike IsWrite r.1 y.1 ∧ PoolIs O Γ κ r.2.1 y.2.1 ∧ IsLoaded r.2.2 y.2.2 ∧ y.2.1.run.On y.2.2 := by
  have w := w64.max
  have hH := HEAD_val
  obtain ⟨s1, s2, s3, s4⟩ := size_eq h
  obtain ⟨s, σ, es, eσ, hσ, pl, sz, ho⟩ := session_at h ts
  have hb' := (state_lt h).1.1 hb
  unfold sign.steps.Pool.test Pool.test
  refine rb (vec_mut _ b hb') ?_
  rintro ⟨y, back⟩ ⟨ey, hv⟩
  have G := put h _ _ .Spent .spent (hv _) trivial ts nofun
  have gx := h.state b.val hb'
  have rc := record_of h hb
  rw [← ey] at gx
  have no (e) : Runs (ok ((.Err e : core.result.Result store.Write Abort), { p with state := back .Spent }, L)) (some (.error e, P.put b.val .spent, l))
    fun r y => Alike IsWrite r.1 y.1 ∧ PoolIs O Γ κ r.2.1 y.2.1 ∧ IsLoaded r.2.2 y.2.2 ∧ y.2.1.run.On y.2.2 := Glaze.Runs.ok ⟨rfl, G, hL, on⟩
  generalize P.state[b.val]! = Y at gx rc
  cases y <;> cases Y <;> try exact gx.elim
  all_goals simp only [uncurry_apply_pair, core.mem.replace]
  all_goals try exact no _
  rename_i v k W X
  have lanes : p.run.request.plan.lanes.val = P.run.ask.plan.lanes := congrArg Plan.lanes h.run.1.request.plan
  have f := pl ▸ hσ.fine.plan.2.2.2.2
  have sl : Check.size P.run.ask.plan.lanes ≤ 1202 := by rcases f with f | f <;> rw [f] <;> decide
  refine rb (Usize.sub_spec (by scalar_tac)) fun a ea => rb (Check.Sized.size _ (by omega)) fun n en => ?_
  have ea : a.val = P.run.size - 1 := by rw [← s1]; scalar_tac
  rw [lanes] at en
  have := Nat.mul_le_mul (show a.val ≤ 31 by omega) (show n.val ≤ 1202 by omega)
  refine rb (Usize.mul_spec (by scalar_tac)) fun m em => rb (Usize.add_spec (by scalar_tac)) fun e ee => ?_
  rw [check_eq, ← ea, ← en, ← em]
  by_cases c1 : msg.len >= e
  swap
  · rw [need_neg fun c => c1 (by simp at c; scalar_tac)]
    simp only [c1, decide_false, Bool.false_eq_true, if_false, bind_tc_ok, branch_err, residual]; exact no _
  have lm : e.val ≤ msg.val.length := by scalar_tac
  rw [need_pos (by simp; omega), lift_ok, eσ, else_some, lift_ok]
  simp only [c1, decide_true, if_true, bind_tc_ok, branch_ok, es]
  refine rb (slice_range msg _ e (by omega)) fun x ex => ?_
  rw [show ((bytes msg.val).drop 12).take m.val = bytes x.val by rw [ex, bytes_take, bytes_drop, hH, ee, hH]; simp]
  refine try_map (Check.Laws.test x hσ (by rw [h.stage (rc trivial) σ eσ]; omega) hL (ho l on) (pl ▸ gx.2.1)) ?_ ?_
  · rintro ⟨r, s', L'⟩ ⟨⟨T, wr, l'⟩, σ'⟩ ⟨q, -⟩
    obtain ⟨⟨t, wr'⟩, rfl, q1, q2, q3, ⟨fl, q7⟩, q5, q6⟩ := alike_ok q
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, to_vec_eq]
    refine rb (slice_from msg e lm) fun z ez => Glaze.Runs.ok ⟨q2, ?_, q3, ?_⟩
    · have G' := with_session G eσ (rc trivial) wt q5 q6
      exact { G' with waiting := .some ⟨rfl, (state_lt h).2.1 hb, gx.1, gx.2.2, pl ▸ q1, by rw [text, vec_mk_val, ez, bytes_drop, ee, hH], by simp at hm ⊢; omega⟩
                      turn := rc trivial }
    · obtain rfl : l' = _ := congrArg Prod.snd q7
      exact ⟨on.1, fun _ => on.2 (by simp [eσ])⟩
  · rintro ⟨r, s', L'⟩ x ⟨q, k⟩
    cases k x rfl
    obtain rfl : r = _ := alike_error q
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual, ← es]; exact no _

end Refine.GlazeLasting.Late
