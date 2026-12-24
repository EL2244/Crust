import Refine.GlazeLasting.Proof.Late.Weigh
/-! # Call toss and Open -/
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

variable [Ext] [Early.Laws] [Strings.Laws] [Pool.Starts] {O : Relation.Fns} [Lanes.Laws] (w64 : Words64) {Γ : Setting} {κ : Key} {p : sign.Pool} {P : Pool O.Part} (h : PoolIs O Γ κ p P)
include w64 h
theorem call_runs [Relation.Fixes O] (msg : Slice U8) (_ : msg.length < 2 ^ 32) :
    Runs (sign.tossed.Pool.call p msg) (P.call cshake (bytes msg.val)) (Gave O Γ κ) := by
  have w := w64.max
  have hH := HEAD_val
  have hK := LINK_val
  have hS := SHORT_val
  obtain ⟨s1, s2, s3, s4⟩ := size_eq h
  obtain ⟨p1, p2⟩ := place_eq h
  unfold sign.tossed.Pool.call Pool.call
  refine on_block h (fun e he => ?_) fun b he hb => ?_
  · simp only [he, branch_err, residual, bind_tc_ok, error_bind]; exact refused h _
  simp only [he, branch_ok, bind_tc_ok, ok_bind]
  have hb' := (state_lt h).1.1 hb
  have bl := (state_lt h).2.1 hb
  have bk := (fits h).blocks_le
  refine rb (vec_at _ b hb') fun y ey => ?_
  have gx := h.state b.val hb'
  have sp := spending w64 h b hb
  have rc := record_of h hb
  rw [← ey] at gx sp
  generalize P.state[b.val]! = Y at gx sp rc
  cases y <;> cases Y <;> try exact gx.elim
  all_goals simp only [bind_tc_ok, check_eq, Bool.false_eq_true, if_false, if_true, branch_err, branch_ok, residual]
  all_goals try exact refused h _
  rename_i c X
  obtain ⟨⟨g1, g2, g3, g4, g5⟩, tz⟩ := gx
  refine rb (sp trivial) ?_
  rintro ⟨_, back⟩ ⟨rfl, G, hv⟩
  have no := refused G
  have lt : p.run.request.set.len.val = P.run.size := by rw [← s1]; simp
  show Runs _ (keep _ _) _
  simp only [uncurry_apply_pair, core.mem.replace, bind_tc_ok, OPENING_eq, zd, ct.open_slice]
  refine rb (Usize.mul_spec (by rw [hK]; scalar_tac)) fun a ea => rb (Usize.add_spec (by rw [ea, hK]; scalar_tac)) fun e ee =>
    rb (Usize.add_spec (by scalar_tac)) fun a1 e1 => rb (Usize.mul_spec (by rw [e1, hK, hS]; scalar_tac)) fun a2 e2 =>
    rb (Usize.add_spec (by rw [e2, e1, hK, hS]; scalar_tac)) fun f ef => rb (sums_bytes_spec w64 G) fun n ⟨en, ln⟩ => ?_
  have ee : e.val = 12 + 22 * P.run.size := by rw [ee, ea, hK, hH, lt, Nat.mul_comm]
  have ef : f.val = 12 + 70 * P.run.size := by rw [ef, e2, e1, hK, hS, hH, lt, Nat.mul_comm]
  clear e1 e2 ea
  refine rb (Usize.add_spec (by scalar_tac)) fun z ez => ?_
  by_cases c1 : msg.len = z
  swap
  · rw [need_neg fun c => c1 (UScalar.eq_of_val_eq (by rw [ez, ef, en]; rw [bytes_length] at c; exact (Slice.len_val msg).trans c)), lift_error, keep_throw]
    simp only [c1, decide_false, Bool.false_eq_true, if_false, bind_tc_ok, branch_err, residual]; exact no _
  have lm : msg.val.length = f.val + n.val := by rw [← ez, ← c1]; simp
  rw [need_pos (by rw [bytes_length, lm, ef, en]; rfl), lift_ok]
  simp only [c1, decide_true, if_true, bind_tc_ok, branch_ok]
  refine rb (slice_range msg _ e (by omega)) fun s es => rb (slice_from msg f (by omega)) fun t et => ?_
  have ls : s.val.length = 22 * P.run.size := by simp [es]; omega
  have bs : ((bytes msg.val).drop 12).take (22 * P.run.size) = bytes s.val := by rw [es, bytes_take, bytes_drop, hH, ee]; simp
  have bt : (bytes msg.val).drop (12 + 70 * P.run.size) = bytes t.val := by rw [et, bytes_drop, ef]
  rw [bs, bt]
  refine rb (read_sums_spec w64 G g1 s t ls (by simp [et]; omega)) fun r hr => ?_
  change Alike _ r (P.readSums _ _ _) at hr
  cases e1 : P.readSums X.called (bytes s.val) (bytes t.val) with
  | error x => rw [e1] at hr; rw [alike_error hr, lift_error, keep_throw]; simp only [branch_err, bind_tc_ok, residual]; exact no _
  | ok x =>
  rw [e1] at hr
  obtain ⟨⟨links, sums⟩, rfl, ⟨k1, k2, k3⟩, k4⟩ := alike_ok hr
  simp only [lift_ok, branch_ok, bind_tc_ok]
  refine rb (Usize.mul_spec (by rw [hS]; scalar_tac)) fun u eu => rb (Usize.add_spec (by rw [eu, hS]; scalar_tac)) fun v ev =>
    rb (Usize.add_spec (by rw [ev, eu, hS]; scalar_tac)) fun v1 ev1 => ?_
  rw [hS, p1] at eu; rw [hS] at ev1
  refine rb (slice_range msg v v1 (by omega)) fun s2' q2 => rb (array_to _ _ (by simp [hS])) fun s3' q3 => ?_
  have k5 : (cut 48 P.run.size (((bytes msg.val).drop (12 + 22 * P.run.size)).take (48 * P.run.size)))[P.run.place]! = bytes s2'.val := by
    rw [GlazeJoined.Sign.cut_take, GlazeJoined.Sign.cut_at _ _ _ p2, q2, bytes_take, bytes_drop, List.drop_drop, show v1.val - v.val = 48 by omega,
      show v.val = 12 + 22 * P.run.size + 48 * P.run.place by omega]
  have k6 : O.string X.part = bytes s3'.val := by rw [← short_front (Relation.Fixes.string _ _ g2), q3, bytes_take, hS]; rfl
  rw [slice_eq, bind_tc_ok, k5, k6]
  by_cases c2 : s2'.val = s3'.val
  swap
  · rw [need_neg fun c => c2 (bytes_inj.1 c), lift_error, keep_throw]
    simp only [c2, decide_false, Bool.false_eq_true, if_false, bind_tc_ok, branch_err, residual]; exact no _
  rw [need_pos (congrArg bytes c2), lift_ok]
  simp only [c2, decide_true, if_true, bind_tc_ok, branch_ok, to_vec_eq]
  refine rb (slice_range msg e f (by omega)) fun st q4 => rb (slice_range msg _ e (by omega)) fun s' es' => rb (slice_from msg f (by omega)) fun t' et' =>
    rb (Strings.Laws.secondView _ s' _ t' (by simp [es']; omega) (by simp [q4]; omega) (by simp [et']; omega)) fun d ed => ?_
  have b4 : ((bytes msg.val).drop (12 + 22 * P.run.size)).take (48 * P.run.size) = bytes st.val := by
    rw [q4, bytes_take, bytes_drop, show f.val - e.val = 48 * P.run.size by omega, ee]
  rw [es', et', ← es, ← et, g1.strings.2.2, deref_val, vec_mk_val] at ed
  have lh : p.run.listed.halves.val.length = 48 * P.run.ask.L.blocks := by
    rw [← ((seeded h.run.2 (tossed_of h.run.2 (rc trivial))).tossed tz).2, ← h.run.1.heard.2.2.2, text, bytes_length]
  refine rb (P := fun x => x.val = c.secret.val.val) ((spec_ok _).2 (to_slice_val _)) fun s8 q8 => rb (extend_spec _ _ (by simp [q8]; omega)) fun o1 q9 =>
    rb (Usize.mul_spec (by rw [hS]; scalar_tac)) fun j ej => rb (Usize.add_spec (by scalar_tac)) fun j1 ej1 =>
    rb (Usize.mul_spec (by rw [hS]; scalar_tac)) fun j2 ej2 => ?_
  have ej1 : j1.val = b.val + 1 := ej1
  rw [hS] at ej ej2
  refine rb (vec_range _ j j2 (by omega)) fun s9 q10 => rb (extend_spec _ _ (by simp [q8, q9, q10]; omega)) fun o2 q11 =>
    rb (vec_mut _ b ((state_lt G).1.1 (by simpa [Pool.put] using hb))) ?_
  rintro ⟨_, back'⟩ ⟨-, hv'⟩
  refine Glaze.Runs.ok ⟨congrArg Except.ok ?_, put h _ _ (.Tossed c ⟨⟨d, links⟩, ⟨st⟩, sums⟩) _ (by rw [hv', hv, List.set_set]) ⟨⟨g1, g2, g3, g4, g5⟩,
    ⟨⟨by rw [b4]; exact ed, k1, k2, k3⟩, b4.symm, by simp [b4, q4]; omega, k4⟩, tz⟩ (tossed_of h.run.2 (rc trivial)) fun _ => rc trivial⟩
  rw [← g3, ← h.run.1.heard.2.2.2, text, q11, q9, q8, q10, ej, show j2.val - 48 * b.val = 48 by omega]
  simp [text, bytes_take, bytes_drop]

theorem open_runs [Relation.Leaves] [Relation.Fixes O] [Tossed.Laws] {C : Check.Fns} [Check.Laws C] {L : store.Loaded} {l : Loaded} (wt : P.waiting = none)
    (hL : IsLoaded L l) (on : P.run.On l) (msg : Slice U8) (_ : msg.length < 2 ^ 32) :
    Runs (sign.tossed.Pool.open p L msg) (P.open cshake C Γ l (bytes msg.val)) fun r y => Gave O Γ κ r y ∧ y.2.run.On l := by
  have w := w64.max
  have hH := HEAD_val
  obtain ⟨s1, s2, s3, s4⟩ := size_eq h
  obtain ⟨p1, p2⟩ := place_eq h
  unfold sign.tossed.Pool.open Pool.open
  refine on_block h (fun e he => ?_) fun b he hb => ?_
  · simp only [he, branch_err, residual, bind_tc_ok, error_bind]; exact Glaze.Runs.ok ⟨⟨rfl, h⟩, on⟩
  simp only [he, branch_ok, bind_tc_ok, ok_bind]
  have hb' := (state_lt h).1.1 hb
  have bl := (state_lt h).2.1 hb
  refine rb (vec_at _ b hb') fun y ey => ?_
  have gx := h.state b.val hb'
  have sp := spending w64 h b hb
  have rc := record_of h hb
  rw [← ey] at gx sp
  generalize P.state[b.val]! = Y at gx sp rc
  cases y <;> cases Y <;> try exact gx.elim
  all_goals simp only [bind_tc_ok, check_eq, Bool.false_eq_true, if_false, if_true, branch_err, branch_ok, residual]
  all_goals try exact Glaze.Runs.ok ⟨⟨rfl, h⟩, on⟩
  rename_i c sn X S
  obtain ⟨⟨g1, g2, g3, g4, g5⟩, ⟨⟨n1, n2, n3, n4⟩, n5, n6, n7⟩, tz⟩ := gx
  refine rb (sp trivial) ?_
  rintro ⟨_, back⟩ ⟨rfl, G, hv⟩
  have no (e) : Runs (ok ((.Err e : core.result.Result (Vec U8) Abort), { p with state := back .Spent })) (some (.error e, P.put b.val .spent))
    fun r y => Gave O Γ κ r y ∧ y.2.run.On l := Glaze.Runs.ok ⟨⟨rfl, G⟩, on⟩
  have lt : p.run.request.set.len.val = P.run.size := by rw [← s1]; simp
  have sd := seeded h.run.2 (tossed_of h.run.2 (rc trivial))
  show Runs _ (keep _ _) _
  simp only [uncurry_apply_pair, core.mem.replace, bind_tc_ok, OPENING_eq, ct.open_slice, pool.Run.sid, to_vec_eq]
  refine rb (Usize.mul_spec (by scalar_tac)) fun a ea => rb (Usize.add_spec (by scalar_tac)) fun z ez => ?_
  have ez : z.val = 12 + 80 * P.run.size := by rw [ez, ea, hH, lt, Nat.mul_comm]; rfl
  by_cases c1 : msg.len = z
  swap
  · rw [need_neg fun c => c1 (UScalar.eq_of_val_eq (by rw [ez]; simpa using c)), lift_error, keep_throw]
    simp only [c1, decide_false, Bool.false_eq_true, if_false, bind_tc_ok, branch_err, residual]; exact no _
  have lm : msg.val.length = 12 + 80 * P.run.size := by rw [← ez, ← c1]; simp
  rw [need_pos (by rw [bytes_length, lm]), lift_ok]
  simp only [c1, decide_true, if_true, bind_tc_ok, branch_ok]
  refine rb (slice_from msg _ (by omega)) fun s es => ?_
  have bs : (bytes msg.val).drop 12 = bytes s.val := by rw [es, bytes_drop, hH]
  have lh : p.run.listed.list.deref.length = P.run.size * P.run.ask.entry := by rw [← sd.list, ← h.run.1.heard.1, text, bytes_length]; simp
  refine rb (opened_spec p.run b _ s ⟨by simp, by omega⟩ (by simp [es]; omega) (P.run.entryOf P.run.list · b.val) fun j hj =>
    spec_mono (Pool.Starts.entryOf _ j b h.run lh (by omega) bl) fun y hy => by rw [hy.1, deref_val, ← h.run.1.heard.1]; rfl) ?_
  rintro ⟨sec, op⟩ ⟨e1, l1, e2⟩
  rw [lt] at e1 l1 e2
  rw [set_eq h, (names h).1] at e2
  simp only [uncurry_apply_pair, Pool.ctx]
  rw [bs, ← e1]
  cases op with
  | false =>
    rw [need_neg fun c => by simpa using e2.2 c, lift_error, keep_throw]
    simp only [Bool.false_eq_true, if_false, bind_tc_ok, branch_err, residual]; exact no _
  | true =>
  rw [need_pos (e2.1 rfl), lift_ok]
  simp only [if_true, bind_tc_ok, branch_ok]
  refine rb (positions_spec _ b sn.view.digest sec.deref p.run.request.set.deref (by simp; omega) _ Relation.Rising fun j =>
    Relation.Leaves.positions _ b _ _ j (by simp; omega)) fun o ⟨e3, h3⟩ => ?_
  simp only [deref_val, set_eq h, (names h).1, n1] at e3 h3
  rw [text, ← e3]
  cases o with
  | none => simp only [core.option.Option.ok_or, bind_tc_ok, branch_err, residual, Option.map_none, else_none, lift_error, keep_throw]; exact no _
  | some ps =>
  obtain ⟨l3, r3⟩ := h3 ps rfl
  simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok, Option.map_some, else_some, lift_ok]
  refine rb (Strings.Laws.tossedLanes _ b _ _ (by simp; omega)) fun vw e4 => ?_
  rw [deref_val, (names h).1, n1] at e4
  have wr := weighed_runs w64 G wt hL on b bl (rc trivial) g1 sn.view.links.deref (by simpa using ⟨by simpa [← n2] using n3, n4⟩) sn.sums.deref
    (by rw [deref_val]; exact n7) vw
  rw [deref_val, n2, e4] at wr
  refine try_keep wr ?_ ?_
  · rintro ⟨r, q⟩ ⟨k, out, Q⟩ ⟨v, -⟩
    obtain ⟨⟨kk, o⟩, rfl, v1, v2, v3, v4, v5, v6, v7, v8⟩ := alike_ok v
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    rw [← g4, text, bytes_length] at g5
    refine rb (extend_spec _ _ (by simp at v3 ⊢; omega)) fun o1 q1 => rb (vec_at _ _ (by omega)) fun at' q2 =>
      rb (Relation.Fixes.opened _ _ at' g2 (r3 _ (q2 ▸ List.getElem_mem _))) fun pf ⟨q3, l4⟩ => rb (extend_spec _ _ (by simp [q1] at v3 l4 ⊢; omega)) fun o2 q4 =>
      rb (slice_from msg _ (by omega)) fun s' es' => rb (vec_mut _ b ((state_lt v4).1.1 (by rw [show Q.state = _ from v5]; simpa [Pool.put] using hb))) ?_
    rintro ⟨_, back'⟩ ⟨-, hv'⟩
    refine Glaze.Runs.ok ⟨⟨congrArg Except.ok ?_, put v4 _ _ _ _ (hv' _) (v6 ▸ ⟨⟨g1, ⟨n1, n2, n3, n4⟩, .some ⟨n5, n6, by rw [text, vec_mk_val, es', ← es],
      by simp [es]; omega, rfl, by simp; omega, by simpa using r3⟩⟩, v1, fun _ => tz⟩) (tossed_of v4.run.2 (v7 ▸ rc trivial)) fun _ => v7 ▸ rc trivial⟩, v8⟩
    rw [← p1, at_map _ _ (by omega), ← q2, ← q3, ← g4, ← show text o = out from v2]
    simp [text, q4, q1]
  · rintro ⟨r, q⟩ x ⟨v, k⟩
    obtain rfl : q = _ := k x rfl
    obtain rfl : r = _ := alike_error v
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual]; exact no _

end Refine.GlazeLasting.Late
