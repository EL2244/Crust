import Refine.GlazeLasting.Proof.Late.Take
import Refine.GlazeJoined.Proof.Rotation
import Refine.GlazeJoined.Proof.Rows
/-! # The tests of a call, and its statement -/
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

theorem clone_fps (v : Vec Fp) : alloc.vec.CloneVec.clone glaze_proof.field.Fp.Insts.CoreCloneClone v = ok v := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec glaze_proof.field.Fp.Insts.CoreCloneClone v.slice fun _ _ => rfl)
  exact e.trans (congrArg ok (by cases r; cases v; simpa using h.symm))

variable [Ext] [Early.Laws] [Strings.Laws] [Pool.Starts] {O : Relation.Fns} (w64 : Words64) {g : glaze_joined.keys.Group} {A Φ} {K : glaze_joined.keys.Key}
  {p : sign.Pool} {P : Pool O.Part} (E : Premises g A Φ K) (h : PoolIs O (setting g A Φ) (keyOf g A K) p P)
include w64 E h
theorem statement_runs (b l : Usize) (hb : b.val < P.run.ask.L.blocks) (hl : l.val < P.run.size) {c C} (hc : CalledIs (setting g A Φ) P.run.ask.L b.val c C)
    (link : Fours) (hw : Words link.val) {toss} (ht : p.run.toss = some toss) :
    Runs (sign.steps.Pool.statement p g b c l link) (P.statement cshake (setting g A Φ) (bytes toss.val) b.val C l.val (fourOf link)) fun o y =>
      ∃ st, o = some st ∧ input st = y ∧ InputOk st ∧ st.attempt.val = b.val * (setting g A Φ).per + C.attempt ∧
        bytes st.context.val = P.ctx P.run.ask.set[l.val]! b.val := by
  have w := w64.max
  obtain ⟨s1, s2, -, s4⟩ := size_eq h
  obtain ⟨c1, c2⟩ := coin_lt h hb hc.numbers.2.1
  have ls : c.scores.val.length = P.run.size := by rw [s2, ← hc.scores.2, ← hc.scores.1.2]; simp
  rw [← hc.numbers.1, GlazeJoined.Sign.per_eq] at c1
  unfold sign.steps.Pool.statement Pool.statement Pool.ctx
  simp only [ht, branch_some, gd, bind_tc_ok, lift, pool.Run.sid, pool.Run.last]
  refine rb (vec_at _ l (by omega)) fun i ei => rb (Usize.mul_spec (by scalar_tac)) fun a ea => rb (Usize.add_spec (by scalar_tac)) fun t et =>
    rb E.1.hash_bytes fun n ⟨en, hn⟩ => rb (array_to _ n (by simp; omega)) fun ct ec => rb (vec_at _ l (by omega)) fun o eo => ?_
  have rd (x : Fours) (i : Usize) (h : i.val < 4) := Mldsa.read_spec x i h
  refine rb (rd _ _ (by simp)) fun f0 e0 => rb (rd _ _ (by simp)) fun f1 e1 => rb (rd _ _ (by simp)) fun f2 e2 => rb (rd _ _ (by simp)) fun f3 e3 => ?_
  have ev : (Array.make 5#usize [o, f0, f1, f2, f3]).to_slice.val = o :: link.val := by rw [four_val link, e0, e1, e2, e3]; simp
  have wo : Canon o := hc.scores.1.1 _ (eo ▸ List.getElem_mem _)
  have so : C.scores[l.val]! = fp o := by rw [← hc.scores.1.2, eo]; exact at_map _ _ (by omega)
  refine rb (GlazeJoined.put_fps_spec _ (fp o :: List.ofFn (fourOf link)) ⟨?_, by rw [ev, four_list]; simp⟩ (by simp)) fun v ⟨e8, l8⟩ => ?_
  · rw [ev]; intro x hx
    rcases List.mem_cons.1 hx with rfl | q
    exacts [wo, hw x q]
  refine rb (GlazeJoined.rowsHold.2.1 _ E.1.row.1).2 fun rc e9 => rb (ctx_spec _ i b) fun ctx ex => ?_
  have l9 : rc.val.length < 2 ^ 10 := by have := GlazeJoined.Sign.record_length g.row; rwa [← e9, bytes_length] at this
  refine rb (GlazeJoined.Sign.digest_spec named_statement _ (by simp [ec] at l8 ⊢; omega)) fun d ed => ?_
  refine rb (E.1.challenge w64 ct (bytes c.c_tilde.val) ⟨by rw [ec, bytes_take, en], by simp [ec, ← en]; omega⟩) fun ch ⟨e10, _⟩ => ?_
  have ea' : t.val = b.val * (setting g A Φ).per + C.attempt := by rw [et, ea, hc.numbers.1]; rfl
  rw [party_at h l (by omega), ← ei, ← ea', so]
  refine Glaze.Runs.bind (GlazeJoined.rotates w64 toss i b).2 fun rot _ _ ⟨e11, _⟩ => rb (GlazeJoined.shifts_spec _ _ _) fun sh ⟨e12, _⟩ =>
    Glaze.Runs.bind (Strings.Laws.lambda toss t) fun lam _ _ ⟨e13, w13⟩ => rb (vec_at _ l (by omega)) fun o' eo' => ?_
  obtain rfl : o = o' := eo.trans eo'.symm
  rw [(names h).1] at ex
  refine Glaze.Runs.ok ⟨_, rfl, ?_, fun x hx => ?_, by simp only [usize_cast_u64], ex⟩
  · simp only [input, ex, ed, e10, e11, e12, e13, usize_cast_u64, parts, to_slice_val, Array.make, Array.from_val, List.map_cons, List.map_nil, deref_val,
      Glaze.two_bytes, ec, bytes_take, en, e9, show bytes v.val = _ from e8, (names h).2, hc.strings.1, hc.strings.2.1, hc.numbers.1]
    rw [show (setting g A Φ).row = _ from E.1.follows.numbers.1.symm]
    rfl
  · simp only [List.cons_append, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | q | q
    exacts [wo, w13 x q, hw x q]

theorem called_runs [Lanes.Laws] [Program.Laws] [Pool.Requests] (b : Usize) (hb : b.val < P.run.ask.L.blocks) (rcd : P.run.record ≠ none) {t T}
    (ht : TakenIs (setting g A Φ) P.run.ask.L t T) :
    Runs (sign.steps.Pool.called p g b t) (P.calling cshake (setting g A Φ) b.val T).run fun r y =>
      Alike (fun c C => CalledIs (setting g A Φ) P.run.ask.L b.val c C ∧ C.attempt = T.asked.k ∧ r.2.seed = t.seed ∧
        ∃ x ∈ r.2.committed.drawn.val[T.asked.k]?, ∃ z ∈ t.committed.drawn.val[T.asked.k]?, x.fixed = z.fixed ∧ x.radius = z.radius) r.1 y := by
  have w := w64.max
  obtain ⟨s1, s2, -, s4⟩ := size_eq h
  obtain ⟨p1, p2⟩ := place_eq h
  obtain ⟨⟨d1, d2, d3, d4, -⟩, bq, ⟨q1, q2, q3, q4, q5, q6⟩, ak, ⟨i1, i2⟩, ⟨x1, x2, x3, x4⟩, -⟩ := id ht
  obtain ⟨c1, c2⟩ := coin_lt h hb i1
  have S := seeded h.run.2 (tossed_of h.run.2 rcd)
  have rq := h.run.1.request
  have no (e) : Runs (ok ((.Err e : core.result.Result sign.Called Abort), t)) (some (.error e : Except Abort Called)) (fun r y =>
      Alike (fun c C => CalledIs (setting g A Φ) P.run.ask.L b.val c C ∧ C.attempt = T.asked.k ∧ r.2.seed = t.seed ∧
        ∃ x ∈ r.2.committed.drawn.val[T.asked.k]?, ∃ z ∈ t.committed.drawn.val[T.asked.k]?, x.fixed = z.fixed ∧ x.radius = z.radius) r.1 y) := Glaze.Runs.ok rfl
  have rr := h.run.1.record
  unfold sign.steps.Pool.called Pool.calling
  rw [← ak] at i1 i2 c1 no ⊢
  rw [← bq]
  simp only [askedOf] at i1 i2 c1 no ⊢
  obtain ⟨ρ, eρ⟩ := Option.ne_none_iff_exists'.1 rcd
  rw [eρ] at rr ⊢
  obtain ⟨rc, er, hρ⟩ : ∃ rc, p.run.record = some rc ∧ RecordIs rc P.run.ask.L ρ := by
    revert rr; cases p.run.record <;> simp
  simp only [core.option.Option.as_ref, bind_tc_ok, else_some, lift_ok, pool.Run.sid, pool.Run.last, zd, zn, gd]
  rw [show core.option.Option.ok_or p.run.record Abort.State = ok (.Ok rc) by rw [er]; rfl]
  simp only [bind_tc_ok, branch_ok, clone_fps]
  rw [← per_eq h] at c1 ⊢
  refine rb (Usize.mul_spec (by scalar_tac)) fun a0 e0 => rb (Usize.add_spec (by scalar_tac)) fun a ea => ?_
  rw [← e0, ← ea] at c1 ⊢
  refine rb (cms_spec p.run b _ (by omega) (by omega) _ (by simp)) fun cms ec => rb (GlazeJoined.sum_leaf_spec _ _ _ _ (by simpa using x1)) fun lf el =>
    rb (GlazeJoined.sum_root_spec _ _ _) fun rt er' => rb (Program.Laws.last a rq.layout hρ c1) fun f ef => rb (Pool.Requests.moved ef) fun f1 ⟨cf, ef1⟩ =>
    rb (alloc.vec.Vec.push_spec _ _ (by omega)) fun sm es => rb (GlazeJoined.bound_spec _ _) fun bo eb => ?_
  simp only [deref_val] at el er' eb
  rw [set_eq h, s1, (names h).1] at ec
  rw [(names h).1] at el
  rw [array_eq, bind_tc_ok]
  refine rb (Usize.mul_spec (by scalar_tac)) fun u eu => rb (Usize.add_spec (by scalar_tac)) fun u1 e1 => ?_
  have e1 : u1.val = p.run.place.val + 1 := by scalar_tac
  refine rb (Usize.mul_spec (by scalar_tac)) fun u2 e2 => ?_
  have eu : u.val = 32 * p.run.place.val := eu
  have e2 : u2.val = 32 * (p.run.place.val + 1) := e1 ▸ e2
  refine rb (vec_range _ u u2 (by omega)) fun s es' => rb (vec_full _) fun s' es'' => ?_
  have k2 : (cut 32 P.run.size (text t.asked.seeds))[P.run.place]! = bytes s.val := by
    rw [GlazeJoined.Sign.cut_at _ _ _ p2, es', bytes_take, bytes_drop, eu, p1, show u2.val - 32 * P.run.place = 32 by omega]; rfl
  have l1 : t.scored.live.val.length = (setting g A Φ).per := q2 ▸ q5
  have l2 : t.scored.scores.val.val.length = (setting g A Φ).per := by rw [← q6, ← q3.2]; simp
  have l3 : t.scored.c_tilde.val.length = (setting g A Φ).per := by rw [← q4, ← q1]; simp [strs]
  have l4 : t.committed.drawn.val.length = (setting g A Φ).per := by rw [← d2, ← d1]; simp
  rw [slice_eq, bind_tc_ok]
  refine rb (vec_at _ _ (by omega)) fun lv e3 => rb (P := fun f => f = true ↔ T.sc.live[t.asked.k.val]! ∧
    (t.asked.scores.val.map fp)[P.run.place]! = T.sc.scores[t.asked.k.val]!) ?_ fun sc e4 => rb (P := fun f => f = true ↔
      bo = t.bound.digest ∧ s.val = s'.val ∧ sc = true ∧ GlazeJoined.InWindow (setting g A Φ) (t.asked.scores.val.map fp ++ [ρ.last P.run.ask.L a.val])) ?_ fun all e5 => ?_
  · rw [← q2, getElem!_pos t.scored.live.val _ (by omega), ← e3, ← q3.2, ← p1, at_map _ _ (by omega), at_map _ _ (by omega)]
    split
    · rename_i c
      refine spec_bind (vec_at _ _ (by omega)) fun f e4 => spec_bind (vec_at _ _ (by omega)) fun f' e5 =>
        spec_mono (Glaze.eq_spec f f' (x4 _ (e4 ▸ List.getElem_mem _)) (q3.1 _ (e5 ▸ List.getElem_mem _))) fun r hr => by rw [hr, e4, e5]; simp [c]
    · rename_i c; simp [c]
  · split
    · split
      · split
        · refine spec_mono (E.1.in_window _ (by
            rw [deref_val, es]; intro x hx
            rcases List.mem_append.1 hx with q | q
            exacts [x4 x q, List.mem_singleton.1 q ▸ cf])) fun r hr => ?_
          rw [hr, deref_val, es, List.map_append, List.map_singleton, ef1]; simp_all
        · simp_all
      · simp_all
    · simp_all
  have key : all = true ↔ GlazeJoined.bound cshake ((P.run.ask.set.zip (cut 32 P.run.size (text t.asked.seeds))).map fun (i, s) => GlazeJoined.padCommit cshake (P.ctx i b.val) s)
      (GlazeJoined.climb (GlazeJoined.sumNode cshake) (GlazeJoined.sumLeaf cshake P.run.sid b.val t.asked.k.val (text t.asked.sum)) t.asked.k.val (strs t.asked.path.val)) =
        (boundOf t.bound).digest ∧ (cut 32 P.run.size (text t.asked.seeds))[P.run.place]! = T.seed ∧ T.sc.live[t.asked.k.val]! ∧
      (t.asked.scores.val.map fp)[P.run.place]! = T.sc.scores[t.asked.k.val]! ∧
      GlazeJoined.InWindow (setting g A Φ) (t.asked.scores.val.map fp ++ [ρ.last P.run.ask.L a.val]) := by
    simp only [Pool.ctx]
    rw [e5, e4, k2, ← d4, es'', ← ec, text, ← el, ← er', ← eb, and_assoc, boundOf, text, bytes_inj, bytes_inj,
      Aeneas.Std.Array.eq_iff]
  rw [check_eq]
  cases all with
  | false =>
    rw [need_neg fun c => by simpa using key.2 c]
    simp only [Bool.false_eq_true, if_false, bind_tc_ok, branch_err, residual, lift_error, run_throw]; exact no _
  | true =>
  rw [need_pos (key.1 rfl), lift_ok]
  simp only [if_true, bind_tc_ok, branch_ok]
  refine rb (E.1.open_sum w64 _ _ (by simp; omega) _ _ _ _ (by simp; omega)) fun o eo => ?_
  simp only [deref_val, set_eq h, (names h).1] at eo
  rw [text, text, ← eo]
  cases o with
  | none => simp only [core.option.Option.ok_or, bind_tc_ok, branch_err, residual, Option.map_none, else_none, lift_error, run_throw]; exact no _
  | some cells =>
  simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok, Option.map_some, else_some, lift_ok]
  refine rb (E.1.steers t.bound.mu cells.deref) fun y ey => rb (vec_at _ _ (by omega)) fun ct e8 => ?_
  rw [deref_val] at ey
  have ect : T.sc.cts[t.asked.k.val]! = bytes ct.val := by rw [← q1, Glaze.strs_index _ _ (by omega), e8]
  rw [show GlazeJoined.steer (setting g A Φ).S (setting g A Φ).file (boundOf t.bound).mu _ (setting g A Φ).signers = _ from ey.symm, ect]
  refine rb (P := fun f => f = true ↔ ∃ z ∈ y.map GlazeJoined.pickOf, z.ct = bytes ct.val) ?_ fun st e9 => ?_
  · cases y with
    | none => simp [core.option.Option.is_some_and]
    | some pick =>
      simp only [core.option.Option.is_some_and, sign.steps.Pool.called.closure.Insts.CoreOpsFunctionFnOnceTuplePickBool.call_once, array_eq, spec_ok,
        decide_eq_true_eq, Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left', Aeneas.Std.Array.eq_iff, ← bytes_inj]
      rfl
  rw [check_eq]
  cases st with
  | false =>
    rw [need_neg fun c => by simpa using e9.2 c]
    simp only [Bool.false_eq_true, if_false, bind_tc_ok, branch_err, residual, lift_error, run_throw]; exact no _
  | true =>
  rw [need_pos (e9.1 rfl), lift_ok]
  simp only [if_true, bind_tc_ok, branch_ok]
  refine rb (Early.Laws.toss h) fun r er => ?_
  rw [← er]
  cases r with
  | Err e => simp only [outcome, branch_err, residual, bind_tc_ok, lift_error, run_throw]; exact no _
  | Ok toss =>
  simp only [outcome, branch_ok, bind_tc_ok, lift_ok, run_option]
  have m1 : p.run.listed.mu.val.length = P.run.ask.L.blocks := by rw [← h.run.2.blocks.2, ← h.run.1.mu.1]; simp
  have m2 : p.run.listed.e.val.length = P.run.ask.L.coins := by rw [← S.e, ← h.run.1.e.2]; simp
  refine Glaze.Runs.bind (Strings.Laws.lambda toss a) fun lam _ _ ⟨e10, w10⟩ => rb (vec_at _ b (by omega)) fun mu e11 =>
    rb (link_spec _ a (by omega) h.run.1.e.1 lam mu ⟨w10, h.run.1.mu.2 _ (e11 ▸ List.getElem_mem _)⟩) fun lk ⟨w12, e12⟩ =>
    rb (Strings.Laws.firstView _ _ _ _ _ (t.asked.scores.val.map fp) ⟨by rw [deref_val]; exact x4, by simp⟩ (by simp; omega)) fun fv e13 =>
    rb (vec_mut _ t.asked.k (by omega)) ?_
  rintro ⟨d, back⟩ ⟨ed, hv⟩
  simp only [uncurry_apply_pair, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, _root_.ct.open]
  rw [(names h).2] at e13
  rw [show Strings.firstView cshake (boundOf t.bound).content _ _ _ _ = _ from e13.symm, ← rq.far]
  refine Glaze.Runs.bind (Lanes.Laws.new _ a _ fv rq.layout (by have := rq.fits.2.2.2.2.2; rw [rq.far]; simp only [Moulin.P] at this; omega) hρ c1 i2)
    fun ln Y _ ⟨e14, e15, _⟩ => Glaze.Runs.ok ⟨⟨?_, ⟨rfl, rfl, rfl⟩, ⟨rfl, i1, rfl⟩, ⟨⟨x4, rfl⟩, by simpa using x3⟩, ⟨w12, ?_⟩, e14, ?_⟩, rfl, rfl, ?_⟩
  · have ok := (d3 d (ed ▸ List.getElem_mem _)).1
    have : T.drawn[t.asked.k.val]!.y = d.y.val.map ip := by rw [← d1, at_map _ _ (by omega), ← ed]; rfl
    rw [this]
    exact ⟨rfl, by simpa using ok.1, by simpa using ok.2⟩
  · rw [e12, e10, ← h.run.1.mu.1, ← h.run.1.e.2, at_map _ _ (by omega), at_map _ _ (by omega), e11]
  · rw [e15, ea, e0, per_eq h]
  · exact ⟨{ d with y := alloc.vec.Vec.new _ }, by rw [hv, List.getElem?_set_self (by omega)]; rfl, d, by rw [ed, List.getElem?_eq_getElem (by omega)]; rfl, rfl, rfl⟩

end Refine.GlazeLasting.Late
