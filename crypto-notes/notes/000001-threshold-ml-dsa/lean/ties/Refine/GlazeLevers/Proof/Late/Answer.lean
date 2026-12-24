import Refine.GlazeLevers.Proof.Late.Called
import Refine.GlazeLevers.Proof.Late.Loops
/-! # The proofs of the other members, and the digit tests -/
noncomputable section
namespace Refine.GlazeLevers.Late
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store check_eq
open GlazeSamples (Loaded IsLoaded IsWrite frame Load.Laws Beside.Laws)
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

variable [Ext] [Early.Laws] [Strings.Laws] [Pool.Starts] [Pool.Requests] [Streams.Laws] [Beside.Laws] [Load.Laws] {O : GlazeSamples.Prover.Fns} [GlazeSamples.Prover.Laws O] (w64 : Words64)
  {g : glaze_joined.keys.Group} {A Φ} {K : glaze_joined.keys.Key} {p : sign.Pool} {P : Pool} (E : Premises g A Φ K)
  (h : PoolIs (setting g A Φ) (keyOf g A K) p P) {L l} (hL : IsLoaded L l) (ts : P.run.toss ≠ none)
include w64 E h hL ts
theorem read_runs (b j : Usize) (hb : b.val < P.run.ask.L.blocks) (hj : j.val < P.run.size) (rcd : P.run.ready[b.val]! ≠ none) {v W} (hw : WeighedIs (setting g A Φ) P.run.ask.L b.val v W)
    (x y : Slice U8) (hx : 48 * Glaze.depth (setting g A Φ).per ≤ x.val.length) (hy : y.val.length < 2 ^ 32) :
    Runs (sign.steps.Pool.read p g L v (Array.make 2#usize [b, j]) x y)
      (P.reading cshake O (setting g A Φ) l b.val W j.val (bytes x.val) (bytes y.val)).run (Alike O.ReadIs) := by
  have w := w64.max
  have hS := SHORT_val
  have hT : glaze_lasting.pairs.TAG.val = 32 := by simp [glaze_lasting.pairs.TAG]
  have hd := depth_le E.1
  obtain ⟨s1, s2, s3, s4⟩ := size_eq h
  obtain ⟨hc, n1, n2, n3, n4⟩ := hw
  obtain ⟨s, σ, es, eσ, hσ, -, sz, -⟩ := session_at h ts
  obtain ⟨toss, et, eT⟩ := toss_at h ts
  obtain ⟨rc, last, ρ, er, eρ, -⟩ := ready_at h b hb rcd
  have ll : v.view.links.val.length = P.run.size := by rw [s2, ← n3, ← n2]; simp
  have no (e) : Runs (ok (.Err e : core.result.Result glaze_lasting_samples.relation.Read Abort)) (some (.error e : Except Abort O.Read)) (Alike O.ReadIs) := Glaze.Runs.ok rfl
  unfold sign.steps.Pool.read Pool.reading
  rw [show Array.index_usize (Array.make 2#usize [b, j]) 0#usize = ok b from rfl, show Array.index_usize (Array.make 2#usize [b, j]) 1#usize = ok j from rfl]
  simp only [gd, bind_tc_ok, lift, GlazeJoined.Sign.per_eq, eT, eρ, lift_ok, run_option] at hx ⊢
  refine rb (Strings.Laws.depth _ (by have := E.1.sizes.per; omega)) fun d ed => rb (Usize.mul_spec (by rw [hS]; scalar_tac)) fun ct ec =>
    rb (vec_at _ j (by omega)) fun lk el => ?_
  rw [hS] at ec
  rw [← ed] at hx hd ⊢
  rw [show W.view.links[j.val]! = fourOf lk by rw [← n2, el]; exact at_map _ _ (by omega)]
  refine Glaze.Runs.bind (statement_runs w64 E h b j hb hj hc lk (n4 _ (el ▸ List.getElem_mem _)) et er) ?_
  rintro _ _ - ⟨st, rfl, rfl, ok, -⟩
  simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok, check_eq]
  by_cases c1 : y.len >= glaze_lasting.pairs.TAG
  swap
  · rw [need_neg fun c => c1 (by simp at c; scalar_tac)]
    simp only [c1, decide_false, Bool.false_eq_true, if_false, bind_tc_ok, branch_err, residual, lift_error, run_throw]; exact no _
  have ly : 32 ≤ y.val.length := by scalar_tac
  rw [need_pos (by simpa using ly), lift_ok, run_option]
  simp only [c1, decide_true, if_true, bind_tc_ok, branch_ok]
  refine rb (vec_at _ j (by omega)) fun i ei => rb (Pool.Starts.places i b h.run hL) fun pl epl => rb (Usize.sub_spec (by scalar_tac)) fun u eu =>
    rb (slice_to y u (by scalar_tac)) fun y' ey => ?_
  have rd := GlazeSamples.Prover.Laws.read (O := O) st ct x y' ok.1 ok.2 epl (by omega) (by simp [ey]; omega)
  rw [ec, ey, bytes_take, show u.val = (bytes y.val).length - 32 by simp; scalar_tac, ei, ← party_at h j (by omega)] at rd
  refine Glaze.Runs.bind rd fun r z _ q => ?_
  cases q with
  | none => simp only [bind_tc_ok, branch_err, residual, else_none, lift_error, run_throw]; exact no _
  | @some r z q =>
  obtain ⟨q1, q2⟩ := GlazeSamples.Prover.Laws.shown q
  simp only [bind_tc_ok, branch_ok, else_some, lift_ok]
  refine rb (slice_to x ct (by omega)) fun s2 e2 => rb (Strings.Laws.shorts s2) fun path e5 => ?_
  rw [show s2.length = 48 * d.val by simp [e2]; omega, Nat.mul_div_cancel_left _ (by norm_num), e2, bytes_take, ec, GlazeJoined.Sign.cut_take] at e5
  refine rb (Strings.Laws.climb _ _ _ _ (by simp)) fun rt e6 => rb (Pool.Starts.node _ rt (by simp)) fun nd e7 => ?_
  rw [e6, short_front q1, deref_val, to_slice_val, shorts_front e5, hc.numbers.1] at e7
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok]
  refine rb (Pool.Starts.kept j b h.run (by have := (seeded h.run.2 ts).late; omega) hj hb) fun kp e9 => ?_
  rw [slice_eq, bind_tc_ok, ← e9, show (input st).context = bytes st.context.val from rfl, ← e7]
  by_cases c2 : nd.to_slice.val = kp.val
  swap
  · rw [need_neg (by simpa [bytes_inj] using c2)]
    simp only [c2, decide_false, Bool.false_eq_true, if_false, bind_tc_ok, branch_err, residual, lift_error, run_throw]; exact no _
  rw [need_pos (by simpa [bytes_inj] using c2), lift_ok, eσ, else_some, lift_ok]
  simp only [c2, decide_true, if_true, bind_tc_ok, branch_ok, core.option.Option.as_ref, es]
  refine rb (Streams.Laws.handed j sign.PROOF _ y hσ.pairs (by rw [← Sess.size, sz]; exact hj) (by simp) (by simp; omega)) fun o eo => ?_
  rw [PROOF_val, to_slice_val, q2] at eo
  rw [← eo]
  cases o with
  | none => rw [need_neg (by simp)]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false, bind_tc_ok, branch_err, residual]; exact no _
  | some _ => rw [need_pos (by simp)]; simp only [core.option.Option.is_some, Option.isSome_some, if_true, bind_tc_ok, branch_ok]; exact Glaze.Runs.ok q

omit hL ts in
theorem places_spec : glaze_lasting.strings.verified p.run.place p.run.request.set.len g.row.core.t ⦃ r =>
    nats r.val = GlazeJoined.verified P.run.place P.run.size (setting g A Φ).T ∧ r.val.length < P.run.size ∧
      ∀ j ∈ r.val, j.val < P.run.size ∧ j.val ≠ P.run.place ⦄ := by
  obtain ⟨s1, s2, s3, s4⟩ := size_eq h
  obtain ⟨p1, p2⟩ := place_eq h
  have sg := E.1.sizes.signers
  have lt : p.run.request.set.len.val = P.run.size := by rw [← s1]; simp
  rw [GlazeJoined.Sign.signers_eq] at s2
  refine spec_mono (Strings.Laws.verified _ _ _ (by omega) (by omega) (by omega) (by omega)) fun r e => ?_
  rw [p1, lt] at e
  refine ⟨e, by have := congrArg List.length e; simp [GlazeJoined.verified] at this; omega, fun j hj => ?_⟩
  have m : j.val ∈ GlazeJoined.verified P.run.place P.run.size g.row.core.t.val := e ▸ List.mem_map_of_mem hj
  exact ⟨GlazeJoined.verified_lt (by omega) m, verified_ne p2 (by omega) m⟩
theorem read_all_runs (b : Usize) (hb : b.val < P.run.ask.L.blocks) (rcd : P.run.ready[b.val]! ≠ none) {v W} (hw : WeighedIs (setting g A Φ) P.run.ask.L b.val v W) (x y : Slice U8) {places}
    (hp : places = GlazeJoined.verified P.run.place P.run.size (setting g A Φ).T) (hx : x.val.length = places.length * P.run.ask.listed (setting g A Φ).per)
    (hy : y.val.length < 2 ^ 32) :
    Runs (sign.steps.Pool.read_all p g L b v x y) (do
      let handed ← (orElse (GlazeJoined.Pool.framed places.length (bytes y.val)) .Form : Except _ _)
      (places.zip ((cut (P.run.ask.listed (setting g A Φ).per) places.length (bytes x.val)).zip handed)).mapM fun (j, y, z) =>
        P.reading cshake O (setting g A Φ) l b.val W j y z : Run _).run (Alike fun r z => List.Forall₂ O.ReadIs r.val z ∧ z.length = places.length) := by
  have w := w64.max
  have s4 := (size_eq h).2.2.2
  unfold sign.steps.Pool.read_all
  simp only [gd, bind_tc_ok]
  refine rb (places_spec w64 E h) fun ps ⟨e3, l3, in3⟩ => ?_
  rw [← hp] at e3
  subst e3
  rw [nats_length] at *
  refine rb (Beside.Laws.spans y ps.len (by simp; omega)) fun o ⟨e4, h4⟩ => ?_
  rw [show ps.len.val = ps.val.length by simp] at e4 h4
  rw [← e4]
  cases o with
  | none => simp only [core.option.Option.ok_or, bind_tc_ok, branch_err, residual]; exact Glaze.Runs.ok rfl
  | some rs =>
  simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok, Option.map_some, else_some, lift_ok]
  obtain ⟨l4, h4⟩ := h4 _ rfl
  refine rb (Pool.Requests.listed h.run.1.request E.1) fun n ⟨en, ln⟩ => ?_
  have deep : 48 * Glaze.depth (setting g A Φ).per ≤ n.val := en ▸ Nat.le_add_right _ _
  rw [← en] at hx ⊢
  unfold sign.steps.Pool.read_all_loop
  generalize hz : (nats ps.val).zip _ = z
  have lz : z.length = ps.val.length := by simp [← hz, l4, cut]
  refine (each_runs _ z _ O.ReadIs _ (by simp [lz]) (fun i it it' u hi nx lu => ?_) fun it it' u nx => ?_).mono fun r y hy q => ?_
  · have hi' : i.val < ps.val.length := lz ▸ hi
    have room : n.val * (i.val + 1) ≤ x.val.length := by rw [hx, Nat.mul_comm ps.val.length]; exact Nat.mul_le_mul_left _ hi'
    have top : n.val * (i.val + 1) ≤ 2 ^ 14 * 32 := Nat.mul_le_mul ln.le (by omega)
    rw [Nat.mul_succ] at room top
    simp only [sign.steps.Pool.read_all_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    refine rb (Usize.mul_spec (by omega)) fun a ea => rb (Usize.add_spec (by scalar_tac)) fun a1 e1 => ?_
    have e1 : a1.val = i.val + 1 := by scalar_tac
    refine rb (Usize.mul_spec (by rw [e1, Nat.mul_succ]; omega)) fun a2 e2 => ?_
    rw [e1, Nat.mul_succ] at e2
    refine rb (slice_range x a a2 (by omega)) fun own eo => rb (vec_at _ i (by omega)) ?_
    rintro ⟨c, d⟩ e5
    refine rb (vec_at _ i (by omega)) fun sp e6 => ?_
    rw [← e5] at e6; subst e6
    simp only [uncurry_apply_pair]
    have ins := h4 _ (e5 ▸ List.getElem_mem _)
    refine rb (slice_range y c d ins) fun other et => rb (vec_at _ i hi') fun j ej => ?_
    have ez : z[i.val] = (j.val, bytes own.val, bytes other.val) := by
      simp only [← hz, List.getElem_zip, List.getElem_map, ← e5, GlazeSamples.spanned, et, eo, bytes_take, bytes_drop, nats, ← ej, cut, List.getElem_range, ea,
        show a2.val - n.val * i.val = n.val by omega]
    rw [ez, ← bind_pure (Pool.reading ..), ← Option.map_id' (x := ExceptT.run _)]
    refine try_map (read_runs w64 E h hL ts b j hb (in3 j (ej ▸ List.getElem_mem _)).1 rcd hw own other (by simp [eo]; omega) (by simp [et]; omega)) ?_ ?_
    · intro r z q
      obtain ⟨a, rfl, q⟩ := alike_ok q
      simp only [branch_ok, bind_tc_ok]
      exact rb (alloc.vec.Vec.push_spec u a (by omega)) fun u' eu => Glaze.Runs.ok ⟨a, u', rfl, eu, q⟩
    · intro r e q
      rw [alike_error q]; simp only [branch_err, bind_tc_ok, residual]; exact Glaze.Runs.ok rfl
  · simp only [sign.steps.Pool.read_all_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
  · cases y with
    | error e => rw [alike_error q]; rfl
    | ok y =>
      obtain ⟨a, rfl, q⟩ := alike_ok q
      exact ⟨q, (mapM_length hy).trans lz⟩

omit w64 E in
theorem digits_runs (on : P.run.On l) (inside : ∀ j ∈ P.run.ask.set, j < l.store.n) (ps : Slice Usize) (hp : ps.val.length < P.run.size ∧
    ∀ j ∈ ps.val, j.val < P.run.size ∧ j.val ≠ P.run.place) (rs : Slice glaze_lasting_samples.relation.Read) {z} (hr : List.Forall₂ O.ReadIs rs.val z ∧ z.length = ps.val.length) :
    Runs (sign.steps.digit_tests L p.run.request.set.deref p.run.place ps rs) (P.verdicts O l (nats ps.val) z) fun r t => r.val.val.map (fun x => decide (x.val ≠ 0)) = t := by
  have := usize_big
  obtain ⟨s1, -, s3, s4⟩ := size_eq h
  obtain ⟨p1, p2⟩ := place_eq h
  have lr := hr.1.length_eq
  have at' (j : Usize) (hj : j.val < P.run.size) : Slice.index_usize p.run.request.set.deref j ⦃ i => i.val = P.run.ask.set[j.val]! ⦄ :=
    spec_mono (Slice.index_usize_spec _ j (by simp; omega)) fun i ei => by rw [party_at h j (by omega), ei]; simp
  unfold sign.steps.digit_tests Pool.verdicts sign.steps.digit_tests_loop
  refine rb (Usize.sub_spec (by simp; omega)) fun n en => rb (alloc.vec.from_elem_spec _ _ _ rfl) fun v ev => ?_
  have en : n.val = P.run.size - 1 := by simp at en; omega
  rw [show ((nats ps.val).zip z).zipIdx = ((nats ps.val).zip z).zipIdx ([] : List (ℕ × O.Read)).length from rfl, fold_places, List.nil_append,
    show ((nats ps.val).zip z).length = ps.len.val - (0#usize).val by simp [hr.2]]
  simp only [zn, bind_tc_ok]
  refine Glaze.Runs.index_loop _ _ (fun _ (r : zeroize.Zeroizing (Vec U64)) (t : List Bool) => r.val.val.map (fun x => decide (x.val ≠ 0)) = t ∧ r.val.val.length = P.run.size - 1) _ _ _ _ _
    (by simp) ⟨by simp [ev.1, en], by simp [ev.1, en]⟩ ?_ ?_
  · rintro i it it' u t - hi nx ⟨rfl, lu⟩
    have hi : i.val < ps.val.length := by simpa using hi
    simp only [sign.steps.digit_tests_loop.body, nx, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
    obtain ⟨j, ej, ej'⟩ := spec_imp_exists (Slice.index_usize_spec ps i (by simpa using hi))
    obtain ⟨j1, j2⟩ := hp.2 j (ej' ▸ List.getElem_mem _)
    obtain ⟨q1, q2, q3⟩ := partner_of h hL on ts inside j1 j2
    simp only [ej, bind_tc_ok]
    refine rb (at' j j1) fun a ea => rb (Load.Laws.toward a hL (ea ▸ q1) (ea ▸ q2)) ?_
    rintro ⟨_, o⟩ ⟨x, mx, -, ho⟩
    obtain ⟨lx, ex⟩ := List.getElem?_eq_some_iff.1 mx
    refine rb (Slice.index_usize_spec rs i (by simp; omega)) fun r er => rb (at' _ (p1 ▸ p2)) fun c ec => ?_
    obtain ⟨-, f2, f3⟩ := hL.store.fine.parts x (ex ▸ List.getElem_mem _)
    have run := GlazeSamples.Prover.Laws.test (O := O) c i (show O.ReadIs r (z[i.val]'(by omega)) by rw [er]; exact (List.forall₂_iff_get.1 hr.1).2 i.val (by omega) (by omega)) (by omega) ho f2 f3
    rw [List.getElem?_eq_getElem (by simp; omega), Option.bind_some, List.getElem_zip]
    simp only [nats, List.getElem_map, ← ej']
    rw [← ea, show l.partner a.val = x by rw [GlazeSamples.Loaded.partner, getElem!_pos l.store.partners _ lx, ex], Pool.Run.party, ← p1, ← ec]
    refine Glaze.Runs.map run fun f b _ hf => spec_bind (Usize.sub_spec (by rw [above]; split <;> omega)) fun k ek => ?_
    rw [above] at ek
    refine spec_bind (vec_mut _ k (by split at ek <;> omega)) ?_
    rintro ⟨_, back⟩ ⟨-, hv⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_, by simp [hv, lu]⟩
    rw [hv, List.map_set, show k.val = if p.run.place.val < j.val then j.val - 1 else j.val by split_ifs at ek ⊢ <;> omega]
    congr 1
    cases b <;> simp_all
  · rintro it it' u t nx ⟨e, -⟩
    simp only [sign.steps.digit_tests_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, e⟩

theorem test_runs [Check.Sized] {C : Check.Fns} [Check.Laws C] (on : P.run.On l) (inside : ∀ j ∈ P.run.ask.set, j < l.store.n) (b : Usize)
    (hb : b.val < P.state.length) (msg : Slice U8) (hm : msg.length < 2 ^ 32) :
    Runs (sign.steps.Pool.test p g L b msg) (P.test cshake O C (setting g A Φ) l b.val (bytes msg.val)) fun r y =>
      Alike IsWrite r.1 y.1 ∧ PoolIs (setting g A Φ) (keyOf g A K) r.2.1 y.2.1 ∧ IsLoaded r.2.2 y.2.2 ∧ y.2.1.run.On y.2.2 := by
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
  have no (e) : Runs (ok ((.Err e : core.result.Result glaze_lasting_samples.store.Write Abort), { p with state := back .Spent }, L)) (some (.error e, P.put b.val .spent, l))
    fun r y => Alike IsWrite r.1 y.1 ∧ PoolIs (setting g A Φ) (keyOf g A K) r.2.1 y.2.1 ∧ IsLoaded r.2.2 y.2.2 ∧ y.2.1.run.On y.2.2 := Glaze.Runs.ok ⟨rfl, G, hL, on⟩
  generalize P.state[b.val]! = Y at gx rc
  cases y <;> cases Y <;> try exact gx.elim
  all_goals simp only [uncurry_apply_pair, core.mem.replace]
  all_goals try exact no _
  rename_i v k W X
  simp only [gd, bind_tc_ok]
  refine rb (places_spec w64 E h) fun ps ⟨e3, l3, in3⟩ => rb (Usize.sub_spec (by scalar_tac)) fun a ea => rb Check.Sized.size fun n en => ?_
  have ea : a.val = P.run.size - 1 := by rw [← s1]; scalar_tac
  refine rb (Usize.mul_spec (by rw [en]; omega)) fun m em => rb (Usize.add_spec (by rw [em, en]; omega)) fun first ef =>
    rb (Pool.Requests.listed h.run.1.request E.1) fun c ⟨ec, lc⟩ => ?_
  have top : ps.val.length * c.val ≤ 32 * 2 ^ 14 := Nat.mul_le_mul (by omega) lc.le
  refine rb (Usize.mul_spec (by simpa using by omega)) fun d ed => ?_
  rw [en, ea] at em
  have ed : d.val = ps.val.length * c.val := by simpa using ed
  refine rb (Usize.add_spec (by omega)) fun e ee => ?_
  rw [check_eq, ← e3, nats_length, ← ec, ← em, ← ed]
  by_cases c1 : msg.len >= e
  swap
  · rw [need_neg fun c => c1 (by simp at c; scalar_tac)]
    simp only [c1, decide_false, Bool.false_eq_true, if_false, bind_tc_ok, branch_err, residual]; exact no _
  have lm : e.val ≤ msg.val.length := by scalar_tac
  rw [need_pos (by simp; omega), lift_ok]
  simp only [c1, decide_true, if_true, bind_tc_ok, branch_ok]
  refine rb (slice_range msg first e (by omega)) fun x ex => rb (slice_from msg e lm) fun y ey => ?_
  have ra := read_all_runs (O := O) w64 E G hL ts b ((state_lt h).2.1 hb) (rc trivial) gx.1 x y e3 (by rw [nats_length]; show _ = _ * P.run.ask.listed _; simp [ex, ← ec]; omega)
    (by simp [ey] at hm ⊢; omega)
  rw [nats_length, show (P.put b.val .spent).run.ask.listed _ = c.val from ec.symm, ey, bytes_drop, ex, bytes_take, bytes_drop,
    show e.val - first.val = c.val * ps.val.length by rw [Nat.mul_comm]; omega, GlazeJoined.Sign.cut_take, ee, ef, hH, ← List.drop_drop] at ra
  rw [← bind_assoc (m := ExceptT Abort Option)]
  refine try_map ra (fun r z q => ?_) fun r e q => ?_
  swap
  · rw [alike_error q]; simp only [branch_err, bind_tc_ok, residual]; exact no _
  obtain ⟨rs, rfl, hr⟩ := alike_ok q
  simp only [branch_ok, bind_tc_ok, core.option.Option.as_ref, es, core.option.Option.ok_or, eσ, else_some, lift_ok]
  refine rb (slice_range msg _ first (by omega)) fun u eu => rb (Check.Laws.read u hσ hL (by rw [sz]; exact gx.2)) fun r q => ?_
  rw [show ((bytes msg.val).drop 12).take m.val = bytes u.val by rw [eu, bytes_take, bytes_drop, ef, hH]; simp]
  cases e1 : C.read σ l X (bytes u.val) with
  | error x => rw [e1] at q; rw [alike_error q]; simp only [branch_err, bind_tc_ok, residual]; exact no _
  | ok x =>
  rw [e1] at q
  obtain ⟨cr, rfl, q, -⟩ := alike_ok q
  simp only [branch_ok, bind_tc_ok, lift_ok, run_option, zd, map_then]
  have dg := digits_runs (O := O) h hL ts on inside ps.deref (by simpa using ⟨l3, in3⟩) rs.deref (by simpa using hr)
  rw [deref_val] at dg
  refine Glaze.Runs.bind dg fun f t _ et => rb (Check.Laws.test f.val.deref hσ hL (ho l on) q) ?_
  rintro ⟨r, L'⟩ ⟨q, same⟩
  rw [deref_val, et] at q same
  cases e2 : C.test σ l x t with
  | error x =>
    rw [e2] at q
    obtain rfl : L' = L := same x e2
    obtain rfl : r = _ := alike_error q
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual]; exact no _
  | ok x =>
    rw [e2] at q
    obtain ⟨T, wr, l'⟩ := x
    obtain ⟨⟨t', wr'⟩, rfl, q1, q2, q3, fl, q4⟩ := alike_ok q
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    obtain rfl : l' = _ := congrArg Prod.snd q4
    have tn : ¬ P.run.Over → P.run.Due := fun z => by
      have := h.turn
      split at this
      · have := this.2; have := (h.run.2.chained (rc trivial)).2; omega
      · exact this z
    exact Glaze.Runs.ok ⟨q2, { G with waiting := .some ⟨⟨_, gx.1⟩, q1⟩, turn := (if_neg nofun).mpr tn }, q3, on⟩

end Refine.GlazeLevers.Late
