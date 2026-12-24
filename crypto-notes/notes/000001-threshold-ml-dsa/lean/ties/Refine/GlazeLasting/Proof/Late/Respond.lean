import Refine.GlazeLasting.Proof.Late.Called
/-! # The proofs of the other members, and the response -/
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

variable [Ext] [Early.Laws] [Strings.Laws] [Pool.Starts] {O : Relation.Fns} [Relation.Leaves] [Relation.Verifies O] [Relation.Checks O] [Tossed.Laws] (w64 : Words64) {g : glaze_joined.keys.Group} {A Φ}
  {K : glaze_joined.keys.Key} {p : sign.Pool} {P : Pool O.Part} (E : Premises g A Φ K) (h : PoolIs O (setting g A Φ) (keyOf g A K) p P)
include w64 E h
theorem fits_runs (ts : P.run.toss ≠ none) (tz : P.run.ask.tossed) (b l k : Usize) (hb : b.val < P.run.ask.L.blocks) (hl : l.val < P.run.size) (st : relation.Statement)
    (ok : InputOk st) {o Y} (ho : OpenedIs (setting g A Φ) o Y) (path : Slice Digest) (x : Slice U8) (hx : x.length < 2 ^ 32) :
    Runs (sign.tossed.Pool.fits p b st o l k path x) (do
      let y ← O.verifyTossed (input st) (P.run.entryOf P.run.roots l.val b.val) (← Merged.coefficients cshake P.run.early (input st).context) Y.positions[l.val]! (bytes x.val)
      pure (decide (∃ x ∈ y, x.2 = (cut 48 P.run.size Y.strings)[l.val]! ∧ Tossed.half cshake (input st).context x.1.1
        (GlazeJoined.climb (GlazeJoined.leafNode cshake 48 (input st).context) x.1.2 k.val (path.val.map front)) = (cut 80 P.run.size Y.sent)[l.val]!.drop 32))) (· = ·) := by
  have w := w64.max
  have hS := SHORT_val
  obtain ⟨s1, s2, s3, s4⟩ := size_eq h
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := ho
  have lh : p.run.listed.roots.deref.length = P.run.size * P.run.ask.entry := by
    rw [← ((seeded h.run.2 ts).tossed tz).1, ← h.run.1.heard.2.1, text, bytes_length]; simp
  have l5 : o.positions.val.length = P.run.size := by rw [s2, ← o6, ← o5]; simp
  have l1 : o.strings.val.length = 48 * P.run.size := by rw [s2, ← o2, ← o1, text, bytes_length]
  have l3 : o.sent.val.length = 80 * P.run.size := by rw [s2, ← o4, ← o3, text, bytes_length]
  unfold sign.tossed.Pool.fits
  simp only [lift, bind_tc_ok, OPENING_eq]
  refine rb (Pool.Starts.entryOf _ l b h.run lh hl hb) fun en ⟨e1, l2⟩ => rb (Strings.Laws.shorts en) fun v e2 => ?_
  rw [deref_val, show bytes p.run.listed.roots.val = P.run.roots from h.run.1.heard.2.1] at e1
  rw [l2, show cut 48 (48 / 48) (bytes en.val) = [bytes en.val] by simp [cut, List.take_of_length_le (show (bytes en.val).length ≤ 48 by simpa using l2.le)]] at e2
  obtain ⟨rt, ev, hr⟩ : ∃ rt, v.val = [rt] ∧ Short rt (bytes en.val) := by
    revert e2; generalize v.val = u; rintro (_ | ⟨a, _ | _⟩); exact ⟨_, rfl, a⟩
  refine rb (vec_at _ _ (by simp [ev])) fun root er => ?_
  obtain rfl : root = rt := by simpa [ev] using er
  have co := Relation.Leaves.coefficients p.run.listed.early st.context.to_slice (by simp)
  rw [h.run.1.heard.2.2.1, to_slice_val] at co
  refine Glaze.Runs.bind co fun gm γ _ hγ => rb (vec_at _ l (by omega)) fun ps ep => ?_
  have eP : Y.positions[l.val]! = nats ps.val := by rw [← o5, ep]; exact at_map _ _ (by omega)
  rw [eP, ← e1]
  refine Glaze.Runs.bind (Relation.Checks.verifyTossed st root _ gm.deref γ ps x ok hr (by rwa [deref_val]) (o7 _ (o5 ▸ List.mem_map_of_mem (ep ▸ List.getElem_mem _))) hx)
    fun r y _ q => ?_
  cases q with
  | none => exact Glaze.Runs.ok (by simp)
  | @some r y q =>
  obtain ⟨got, str⟩ := r
  obtain ⟨⟨q1, q2⟩, q3⟩ := q
  refine rb (Strings.Laws.climb _ _ k path (by simp)) fun ov e3 => rb (array_to _ _ (by simp [hS])) fun s5 e5 => rb (Usize.mul_spec (by rw [hS]; omega)) fun a ea =>
    rb (Usize.add_spec (by show _ + 1 ≤ _; omega)) fun j ej => ?_
  have ej : j.val = l.val + 1 := ej
  refine rb (Usize.mul_spec (by rw [hS]; omega)) fun a2 ea2 => ?_
  rw [hS] at ea ea2
  refine rb (vec_range _ a a2 (by omega)) fun s6 e6 => ?_
  have k5 : y.2 = bytes s5.val := by rw [← short_front q3, e5, bytes_take, hS]; rfl
  have k6 : (cut 48 P.run.size Y.strings)[l.val]! = bytes s6.val := by
    rw [GlazeJoined.Sign.cut_at _ _ _ hl, ← o1, e6, bytes_take, bytes_drop, ea, show a2.val - 48 * l.val = 48 by omega]; rfl
  rw [slice_eq, bind_tc_ok]
  by_cases c : s5.val = s6.val
  swap
  · rw [decide_eq_false c, k6]; exact Glaze.Runs.ok (by simp [k5, bytes_inj, c])
  rw [decide_eq_true c]
  refine rb (Tossed.Laws.half _ _ _ (by simp)) fun hf e7 => rb (array_to _ _ (by simp [hS])) fun s8 e8 => rb (Usize.mul_spec (by show 80 * _ ≤ _; omega)) fun u eu => ?_
  have eu : u.val = 80 * l.val := eu
  refine rb (Usize.add_spec (by show _ + 32 ≤ _; omega)) fun u1 eu1 => rb (Usize.add_spec (by show _ + 1 ≤ _; omega)) fun j1 ej1 => ?_
  have ej1 : j1.val = l.val + 1 := ej1
  refine rb (Usize.mul_spec (by show 80 * _ ≤ _; omega)) fun u2 eu2 => ?_
  have eu1 : u1.val = 80 * l.val + 32 := eu ▸ eu1
  have eu2 : u2.val = 80 * (l.val + 1) := ej1 ▸ eu2
  refine rb (vec_range _ u1 u2 (by omega)) fun s9 e9 => ?_
  have k8 : bytes s8.val = Tossed.half cshake (input st).context y.1.1
      (GlazeJoined.climb (GlazeJoined.leafNode cshake 48 (input st).context) y.1.2 k.val (path.val.map front)) := by
    rw [e8, bytes_take, e7, hS, List.take_left' (half_length ..), ← short_front q1, ← short_front q2, to_slice_val]
    rw [to_slice_val] at e3
    exact congrArg _ e3
  have k9 : (cut 80 P.run.size Y.sent)[l.val]!.drop 32 = bytes s9.val := by
    rw [GlazeJoined.Sign.cut_at _ _ _ hl, ← o3, e9, bytes_take, bytes_drop, List.drop_take, List.drop_drop, eu1, show u2.val - (80 * l.val + 32) = 80 - 32 by omega]; rfl
  rw [slice_eq]
  rw [k6, k9]
  exact Glaze.Runs.ok (by simp [k5, ← k8, bytes_inj, c])

theorem holds_runs (b l : Usize) (hb : b.val < P.run.ask.L.blocks) (hl : l.val < P.run.size) {v W} (hw : WeighedIs (setting g A Φ) P.run.ask.L b.val v W)
    (tz : W.tossed.isSome → P.run.ask.tossed) (x : Slice U8) (hx : x.length < 2 ^ 32) :
    Runs (sign.steps.Pool.holds p g b v l x) (P.holds cshake (setting g A Φ) b.val W l.val (bytes x.val)) (· = ·) := by
  have w := w64.max
  have hS := SHORT_val
  have hd := depth_le E.1
  obtain ⟨s1, s2, s3, s4⟩ := size_eq h
  obtain ⟨hc, ⟨n1, n2, n3, n4⟩, ho⟩ := hw
  have ll : v.view.links.val.length = P.run.size := by rw [s2, ← n3, ← n2]; simp
  unfold sign.steps.Pool.holds Pool.holds
  simp only [gd, bind_tc_ok, lift, GlazeJoined.Sign.per_eq]
  refine rb (Strings.Laws.depth _ (by have := E.1.sizes.per; omega)) fun d ed => rb (Usize.mul_spec (by rw [hS]; scalar_tac)) fun ct ec =>
    rb (vec_at _ l (by omega)) fun lk el => ?_
  rw [hS] at ec
  simp only [← ed]
  rw [← h.run.1.toss, show W.view.links[l.val]! = fourOf lk by rw [← n2, el]; exact at_map _ _ (by omega)]
  cases et : p.run.toss with
  | none =>
    unfold sign.steps.Pool.statement
    simp only [et, branch_none, bind_tc_ok, from_residual_eq]; exact Glaze.Runs.ok rfl
  | some toss =>
  have ts : P.run.toss ≠ none := by rw [← h.run.1.toss, et]; nofun
  refine Glaze.Runs.bind (statement_runs w64 E h b l hb hl hc lk (n4 _ (el ▸ List.getElem_mem _)) et) ?_
  rintro _ _ - ⟨st, rfl, rfl, ok, -⟩
  dsimp only
  split
  · rw [if_pos (by simp; scalar_tac)]; exact Glaze.Runs.ok rfl
  have le : 48 * d.val ≤ x.val.length := by scalar_tac
  rw [if_neg (by simpa using le)]
  refine rb (slice_to x ct (by omega)) fun s es => rb (Strings.Laws.shorts s) fun path e5 => ?_
  rw [show s.length = 48 * d.val by simp [es]; omega, Nat.mul_div_cancel_left _ (by norm_num), es, bytes_take, ec, GlazeJoined.Sign.cut_take] at e5
  rw [← shorts_front e5, ← hc.numbers.1]
  revert tz
  generalize v.tossed = vt at ho ⊢
  generalize W.tossed = Wt at ho ⊢
  cases ho with
  | @some o Y ho =>
    intro tz
    refine rb (slice_from x ct (by omega)) fun π eπ => ?_
    rw [show (bytes x.val).drop (48 * d.val) = bytes π.val by rw [eπ, bytes_drop, ec]]
    simpa only [deref_val] using fits_runs w64 E h ts (tz rfl) b l v.called.attempt hb hl st ok ho path.deref π (by simp [eπ] at hx ⊢; omega)
  | none =>
    intro _
    refine rb (slice_from x ct (by omega)) fun π eπ => ?_
    rw [show (bytes x.val).drop (48 * d.val) = bytes π.val by rw [eπ, bytes_drop, ec]]
    refine Glaze.Runs.map (Relation.Verifies.verify st ok π) fun r y _ q => ?_
    cases q with
    | none => exact (spec_ok _).2 (by simp)
    | @some r y q =>
    have lh : p.run.listed.list.deref.length = P.run.size * P.run.ask.entry := by rw [← (seeded h.run.2 ts).list, ← h.run.1.heard.1, text, bytes_length]; simp
    refine spec_bind (Strings.Laws.climb _ _ _ _ (by simp)) fun rt e6 => spec_bind (Strings.Laws.node _ _ _ (by simp)) fun nd e7 =>
      spec_bind (array_to nd _ (by simp [hS])) fun s5 e8 => spec_bind (Pool.Starts.entryOf _ l b h.run lh hl hb) fun en ⟨e9, _⟩ => ?_
    rw [e6, short_front q.1, short_front q.2, deref_val, to_slice_val] at e7
    rw [deref_val, show bytes p.run.listed.list.val = P.run.list from h.run.1.heard.1] at e9
    have k5 : bytes s5.val = _ := (by rw [e8, bytes_take, hS]; rfl : bytes s5.val = front nd).trans (short_front e7)
    rw [slice_eq, spec_ok, ← e9]
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left', decide_eq_decide, ← bytes_inj, k5]
    rfl

theorem respond_runs (b : Usize) (hb : b.val < P.run.ask.L.blocks) {v W} (hw : WeighedIs (setting g A Φ) P.run.ask.L b.val v W)
    (tz : W.tossed.isSome → P.run.ask.tossed) (x : Slice U8) (hx : x.length < 2 ^ 32) :
    Runs (sign.steps.Pool.respond p g K b v x) (P.respond cshake (setting g A Φ) (keyOf g A K) b.val W (bytes x.val)).run fun r y => outcome text r = y := by
  have w := w64.max
  obtain ⟨s1, s2, s3, s4⟩ := size_eq h
  obtain ⟨p1, p2⟩ := place_eq h
  have sg := E.1.sizes.signers
  have lt : p.run.request.set.len.val = P.run.size := by rw [← s1]; simp
  rw [GlazeJoined.Sign.signers_eq] at s2
  unfold sign.steps.Pool.respond Pool.respond
  simp only [gd, bind_tc_ok]
  refine rb (Strings.Laws.verified _ _ _ (by omega) (by omega) (by omega) (by omega)) fun places e3 => ?_
  rw [p1, lt] at e3
  have l3 : places.val.length ≤ 25 := by have := congrArg List.length e3; simp [GlazeJoined.verified] at this; omega
  rw [show GlazeJoined.verified P.run.place _ (setting g A Φ).T = _ from e3.symm, nats_length]
  refine rb (spans_spec w x hx _ (by simp; omega)) fun o ⟨e4, h4⟩ => ?_
  rw [show places.val.length = places.len.val by simp, ← e4]
  cases o with
  | none => simp only [core.option.Option.ok_or, bind_tc_ok, branch_err, residual]; exact Glaze.Runs.ok rfl
  | some rs =>
  simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok, Option.map_some, else_some, lift_ok]
  obtain ⟨l4, h4⟩ := h4 _ rfl
  have l4 : rs.val.length = places.val.length := by simpa using l4
  unfold sign.steps.Pool.respond_loop
  generalize hz : (nats places.val).zip _ = z
  have lz : z.length = places.val.length := by simp [← hz, l4]
  suffices ∀ n (it : Span), it.end = places.len → it.start.val + n = places.val.length → Runs (loop _ it) (ExceptT.run ((z.drop it.start.val).forM _ >>= _)) _ from
    this _ _ rfl (Nat.zero_add _)
  intro n
  induction n with
  | zero =>
    intro it h1 h2
    obtain ⟨⟨o, it'⟩, nx, e1, -⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
    rw [h1, if_neg (by simp; omega)] at e1
    obtain ⟨rfl, -⟩ := e1
    rw [Glaze.loop_turn, List.drop_of_length_le (by omega)]
    simp only [sign.steps.Pool.respond_loop.body, nx, bind_tc_ok, zd, uncurry_apply_pair, bind_assoc]
    obtain ⟨y1, y2, y3⟩ := hw.1.y
    refine rb E.1.hash_bytes fun n ⟨en, hn⟩ => rb (array_to _ n (by simp; omega)) fun ct e4 =>
      rb (E.1.challenge w64 ct (bytes v.called.c_tilde.val) ⟨by rw [e4, bytes_take, en], by simp [e4, ← en]; omega⟩) fun ch ⟨e5, sm⟩ =>
      rb (Strings.Laws.label _) fun lb e6 => rb (Early.Laws.response lb ch _ E h.key.1 sm (by simpa [← y1] using y2)
        (by rw [deref_val]; exact fun u hu => y3 _ (y1 ▸ List.mem_map_of_mem hu))) fun out e7 => Glaze.Runs.ok (congrArg Except.ok ?_)
    rw [e7, e6, e5, deref_val, y1, hw.1.strings.2.1, hw.2.1.1]
  | succ n ih =>
    intro it h1 h2
    obtain ⟨⟨o, it'⟩, nx, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
    rw [h1, if_pos (by simp; omega)] at e1
    obtain ⟨rfl, e1⟩ := e1
    have hi : it.start.val < places.val.length := by omega
    rw [Glaze.loop_turn, List.drop_eq_getElem_cons (by omega), List.forM, bind_assoc, bind_assoc, run_option]
    simp only [sign.steps.Pool.respond_loop.body, nx, bind_tc_ok, uncurry_apply_pair, bind_assoc, alloc.vec.Vec.index_slice_index]
    refine rb (vec_at' _ _ hi) fun l el => ?_
    have ml : l.val ∈ GlazeJoined.verified P.run.place P.run.size g.row.core.t.val := e3 ▸ List.mem_map_of_mem (el ▸ List.getElem_mem _)
    refine rb (vec_at' _ _ (l4 ▸ hi)) fun sp e4 => ?_
    obtain ⟨u, u'⟩ := sp
    simp only [uncurry_apply_pair, bind_assoc]
    refine rb (vec_at' _ _ (l4 ▸ hi)) fun sp e5 => ?_
    rw [← e4] at e5; subst e5
    simp only [uncurry_apply_pair, bind_assoc]
    refine rb (slice_range x u u' (h4 _ (e4 ▸ List.getElem_mem _))) fun y ey => ?_
    have ez : z[it.start.val]'(by omega) = (l.val, bytes y.val) := by
      simp only [← hz, List.getElem_zip, List.getElem_map, ← e4, piece, ey, bytes_take, bytes_drop, nats, ← el]
    rw [ez]
    refine Glaze.Runs.bind (holds_runs w64 E h b l hb (GlazeJoined.verified_lt (by omega) ml) hw tz y (by simp [ey] at hx ⊢; omega)) fun r _ _ hy => ?_
    subst hy
    rw [check_eq]
    cases r with
    | false => rw [need_neg (by simp)]; simp only [Bool.false_eq_true, if_false, bind_tc_ok, branch_err, residual]; exact Glaze.Runs.ok rfl
    | true =>
      rw [need_pos rfl, lift_ok]
      simp only [if_true, bind_tc_ok, branch_ok, ← e1]
      exact ih it' (e2.trans h1) (by omega)

end Refine.GlazeLasting.Late
