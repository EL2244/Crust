import Refine.PingoHelped.Proof.Keys.Sums
/-! # Round 5 -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo (Crypto Obeys xor enrolled didOf context tagOf Reading Doing formed)
open pingo (Keys)
open ControlFlow
namespace Kg
open Refine.Pingo Refine.Pingo.Kg
variable {k : keygen.KeyGen} {s : Run}
open Refine.Pingo.Sto (cell cell_set vget vmut sget aget grid_spec)

theorem steps_le (x : Plan) : x.steps ≤ 2816 ∧ (x.steps * 10 + 7) / 8 = x.steps * 10 / 8 := by unfold Plan.steps; split <;> omega
/-- On stock pieces no fraction is taken away. -/
theorem image_steps (x : Plan) (rho : Bytes) (l : List ℕ) (h : l.length = x.steps) :
    Run.imageOf x rho (fun c => (l[c.val]! : ℕ), fun c => (l[1280 + c.val]! : ℕ)) =
      Refine.Pingo.Run.imageOf rho (fun c => (l[c.val]! : ℕ), fun c => (l[1280 + c.val]! : ℕ)) := by
  unfold Run.imageOf Refine.Pingo.Run.imageOf
  split
  · rename_i c
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (by rw [h, Plan.steps, if_pos c])
    have z : Common.image (Fips204.toMat (matrix rho)) (fun c => (([] : List ℕ)[c.val]! : ℕ), fun c => (([] : List ℕ)[1280 + c.val]! : ℕ)) =
        (0 : Fq) • Common.image (Fips204.toMat (matrix rho)) (0, 0) := by
      have e (n) : Common.modq (fun c : Fin (n * 256) => ((0 : ℕ) : ℤ)) = (0 : Fq) • Common.modq 0 := by funext c; simp [Common.modq]
      simp only [Common.image, smul_add, ← Common.app_smul]
      exact congrArg₂ (· + ·) (congrArg _ (e 5)) (e 6)
    rw [z, smul_smul, smul_smul, mul_zero, mul_zero]
  · rfl
set_option maxRecDepth 40000 in
theorem summed_runs (hw : Words64) (h : Fixed k s)
    (ll : bytes k.listed.val = s.listed ∧ s.listed.length = (64 + s.k.x.part) * s.N ∧ bytes k.sid.val = s.k.sid)
    (ht : bytes k.salt.val = s.k.salt ∧ bytes k.rho.val = s.rho) (x : Slice U8) :
    Runs (keygen.KeyGen.summed k x) ((range s.N).mapM (opened s) (bytes x.val)).run fun r y => match y with
      | .ok v => if v.2 = [] then ∃ o, r = .Ok o ∧ bytes o.val = recordText (recordOf s v.1) else r = .Err .Malformed
      | .error e => r = .Err e := by
  have n := h.n
  have sl := steps_le s.k.x
  have fl := fraction_len_spec h.setup.1.plan.1
  unfold keygen.KeyGen.summed keygen.KeyGen.summed_loop0
  simp only [k_eq, bind_tc_ok, rows.Plan.impl.row]
  refine Runs.step ?_; step with reader_new_spec x as ⟨r, _, hr⟩
  refine Runs.step ?_; step with fl.1 as ⟨cut, hc⟩
  refine Runs.step ?_; step with fl.2.1 as ⟨count, hn⟩
  refine Runs.step ?_; step as ⟨v, hv, _⟩
  refine Runs.step (spec_mono (grid_spec (inst := core.clone.CloneU32) (fun _ => rfl) 0#u32 6#usize) fun g ⟨g1, g2⟩ => ?_)
  rw [← n.1]
  rw [hn] at hv
  refine mapM_loop _ _ (fun ys m (z : pingo.wire.Reader × alloc.vec.Vec U32 × alloc.vec.Vec Mldsa.Poly) => Left z.1 m ∧
    Steps s.k.x.steps z.2.1.val (fun c => (ys.map (·.1[c]!)).sum % 1024) ∧ Has z.2.2.val 6 fun c => ((ys.map (·.2[c]!)).sum : ℕ)) _ k.s.n _ _
    ⟨hr, ⟨by rw [hv]; exact List.length_replicate, fun c hc => by
      rw [hv, getElem!_pos _ c (by rw [List.length_replicate]; exact hc), List.getElem_replicate]; exact ⟨rfl, show 0 % 1024 < 1024 by decide⟩⟩,
      g1, fun c hc => by rw [g2 _ (by simp; omega) _ (by omega)]; exact ⟨by decide, rfl⟩⟩ ?_ ?_
  · rintro j it it' ⟨b, st, t⟩ ys m hj e - ⟨q1, q2, q3⟩
    rw [n.1] at hj
    simp only [keygen.KeyGen.summed_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
    unfold opened
    rw [run_bind]
    refine (take_at q1 _ 64 (by simp)).bind (fun sd r1 _ m1 _ hop h1 _ => ?_) fun e _ _ => by
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨_, rfl, rfl⟩
    obtain ⟨rfl, -⟩ := hop
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine Runs.step (spec_mono (unpadded_spec h ll j hj sd) fun r4 h4 => ?_)
    rw [run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
    dsimp only at h4
    split_ifs at h4 ⊢ with q
    swap
    · rw [h4]; simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨_, rfl, rfl⟩
    obtain ⟨op, rfl, eop, lo'⟩ := h4
    dsimp only
    rw [← eop, within_run _ _ _ (by rw [bytes_length, lo', Plan.part])]
    have lop : op.val.length = cut.val + 4416 := by rw [lo', hc, Plan.part]
    simp only [branch_ok, bind_tc_ok]
    refine Runs.some ?_
    step as ⟨p, hp, _⟩
    step with unpack_spec hw pingo.ramp.GRID (by simp [pingo.ramp.GRID]) p count (by omega) as ⟨r2, h2⟩
    rw [hp, show op.val.slice 0 cut.val = op.val.take cut.val from rfl, bytes_take, show pingo.ramp.GRID.val = 10 by simp [pingo.ramp.GRID], hn, hc] at h2
    rcases g : getBits (.replicate s.k.x.steps 10) ((bytes op.val).take (s.k.x.steps * 10 / 8)) with _ | fr <;> rw [g] at h2 <;> rcases r2 with pt | e <;> first | exact h2.elim | skip
    · cases (show e = _ from h2); simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 (by first | exact ⟨_, rfl, rfl⟩ | rfl)
    obtain ⟨-, f1, f2⟩ := getBits_some g
    rw [List.length_replicate] at f1 f2
    have hpt : Steps s.k.x.steps pt.val (fr[·]!) := by
      have lp : pt.val.length = s.k.x.steps := by rw [← f1, ← show nats pt.val = fr from h2, nats, List.length_map]
      refine ⟨lp, fun c hc => ⟨by rw [getElem!_pos pt.val c (by omega)]; exact nats_get h2 c _, ?_⟩⟩
      have := f2 c hc; rwa [getElem!_pos (List.replicate s.k.x.steps 10) c (by rw [List.length_replicate]; exact hc), List.getElem_replicate] at this
    simp only [branch_ok, bind_tc_ok, Option.elim]
    refine spec_bind (steps_loop st.slice pt.deref q2 (by rw [deref_val]; exact hpt)) fun st' q4 => ?_
    step as ⟨p2, hp2, _⟩
    step with Sto.image_spec hw p2 as ⟨r3, h3⟩
    rw [hp2, ← List.take_of_length_le (l := op.val.drop cut.val) (i := 4416) (by simp; omega), bytes_take, bytes_drop, hc] at h3
    rcases g2 : getBits (.replicate 1536 23) (((bytes op.val).drop (s.k.x.steps * 10 / 8)).take 4416) with _ | tt <;> rw [g2] at h3 <;> simp only [Option.elim] at h3 ⊢
    · rcases r3 with _ | e; exact h3.elim
      cases (show e = _ from h3); simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 (by first | exact ⟨_, rfl, rfl⟩ | rfl)
    split_ifs at h3 ⊢ with c
    swap
    · rcases r3 with _ | e; exact h3.elim
      cases (show e = _ from h3); simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 (by first | exact ⟨_, rfl, rfl⟩ | rfl)
    rcases r3 with im | e; swap; exact h3.elim
    obtain ⟨i1, i2, -⟩ := h3
    simp only [branch_ok, bind_tc_ok]
    step with add_rows t.slice im.deref q3 (g' := fun c => (tt[c]! : ℕ)) (by
      rw [deref_val]; exact ⟨i1.1, fun d hd => by
        rw [i1.2 d hd]; exact ⟨by beta_reduce; rw [getElem!_pos tt d (by omega)]; exact c _ (List.getElem_mem _), rfl⟩⟩) as ⟨t', q5⟩
    refine ⟨_, rfl, h1, ⟨q4.1, fun c hc => ?_⟩, q5.congr fun c _ => by simp⟩
    have := q4.2 c hc
    show (st'.val[c]!).val = _ ∧ _
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at this ⊢; omega
  · rintro it it' ⟨b, st, t⟩ ys m e - ⟨q1, q2, q3⟩
    simp only [keygen.KeyGen.summed_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, k_eq, keygen.KeyGen.lst, bind_assoc]
    step with done_spec q1 as ⟨d, hd⟩
    rw [hd]
    split
    swap
    · simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 (by first | exact ⟨_, rfl, rfl⟩ | rfl)
    simp only [branch_ok, bind_tc_ok]
    let steps := (range s.k.x.steps).map fun c => (ys.map (·.1[c]!)).sum % 1024
    have G : pingo.ramp.GRID.val = 10 := by simp [pingo.ramp.GRID]
    have ev : nats st.val = steps := List.ext_getElem (by rw [nats, List.length_map, List.length_map, List.length_range, q2.1]) fun i i1 _ => by
      rw [nats, List.length_map] at i1
      simp only [steps, nats, List.getElem_map, List.getElem_range]
      rw [← getElem!_pos st.val i i1, (q2.2 i (q2.1 ▸ i1)).1]
    have ls : steps.length = s.k.x.steps := by simp [steps]
    have lst' : st.val.length = s.k.x.steps := q2.1
    refine spec_bind (pack_spec hw pingo.ramp.GRID (by omega) st.deref _ (fun u c => ?_) (by simp; omega)) fun pk hpk => ?_
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (show u ∈ st.val from deref_val st ▸ c)
      have := q2.2 i (q2.1 ▸ hi)
      rw [← getElem!_pos st.val i hi, G]; exact this.1.trans_lt this.2
    have hpk : bytes pk.val = putBits (.replicate s.k.x.steps 10) steps := by simpa [G, ev, lst'] using hpk
    refine spec_bind (fraction_spec hw h.setup.1.plan.1 pk.deref) fun r2 h2 => ?_
    rw [deref_val, hpk, (getBits_iff ..).2 ⟨by simpa using ls, fun i hi => by
      rw [List.length_replicate] at hi
      rw [range_get _ _ _ hi, getElem!_pos _ i (by simpa using hi), List.getElem_replicate]; omega, rfl⟩] at h2
    rcases r2 with ph | e; swap; exact h2.elim
    obtain ⟨p1, p2, p3⟩ := h2
    simp only [branch_ok, bind_tc_ok]
    refine spec_bind (image_of_spec k.rho ph.deref (fun c => (steps[c.val]! : ℕ), fun c => (steps[1280 + c.val]! : ℕ)) (by
      rw [deref_val]
      refine ⟨p1, fun c hc => ⟨p2.2 _ (by omega) _ (Nat.mod_lt _ (by decide)), (p3 c hc).trans (congrArg (· * _) ?_)⟩⟩
      have : (Refine.Pingo.Run.coeffs (fun c => (steps[c.val]! : ℕ), fun c => (steps[1280 + c.val]! : ℕ)))[c]! = (steps[c]! : ℕ) := by
        rw [Refine.Pingo.Run.coeffs, getElem!_pos _ c (by simp only [List.length_append, List.length_ofFn]; omega)]
        by_cases g : c < 1280
        · rw [List.getElem_append_left (by simpa only [List.length_ofFn] using g), List.getElem_ofFn]
        · rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega), List.getElem_ofFn]
          simp only [List.length_ofFn]; congr 2; omega
      rw [this, Int.cast_natCast])) fun less hl => ?_
    rw [← image_steps s.k.x _ _ ls] at hl
    step with sub_rows t less q3 hl as ⟨t', ht'⟩
    refine spec_bind (hash_spec "pingo/key-list" _ (by decide +kernel) (by decide) (by decide) _) fun y hy => ?_
    step with digest64_spec hy as ⟨lst, el⟩
    refine spec_bind (record_spec hw _ _ _ _ k.rho st.deref sl.1 (by rw [deref_val]; exact q2) t'.deref (by rw [deref_val]; exact ht') (recordOf s ys).t
      fun i hi => ?_) fun o ho => (spec_ok _).2 ⟨_, rfl, o, rfl, ?_⟩
    · simp only [recordOf]
      rw [getElem!_pos _ i (by rw [List.length_ofFn]; exact hi), List.getElem_ofFn, spread, dif_pos hi, ht.2]
    · rw [ho, h.setup.1.did, ll.2.2, ht.1, ht.2, show bytes lst.val = hashed "pingo/key-list" (s.k.sid ++ s.listed) 64 by rw [el]; simp [ll.1, ll.2.2]]; rfl

set_option maxRecDepth 40000 in
theorem certify_runs [Keys] {C : Crypto} (hC : Obeys C) (hw : Words64) (h : Fixed k s)
    (ll : bytes k.listed.val = s.listed ∧ s.listed.length = (64 + s.k.x.part) * s.N ∧ bytes k.sid.val = s.k.sid)
    (ht : bytes k.salt.val = s.k.salt ∧ bytes k.rho.val = s.rho) (x : Slice U8) :
    Runs (keygen.KeyGen.certify k x) (s.certify C (bytes x.val)).run (Res fun r y => bytes r.2.1.val = y.1.1 ∧ bytes r.2.2.val = y.1.2.2 ∧
      r.2.1.val.length ≤ 8224 ∧
      y.1.2.1 = two s.k.i ++ y.1.1 ++ s.k.held.flatMap s.k.seed ++ tagOf (bytes r.1.val) s.k.i (s.k.held.flatMap s.k.seed)) := by
  unfold keygen.KeyGen.certify Run.certify
  rw [run_bind]
  refine Runs.bind (summed_runs hw h ll ht x) ?_
  rintro r (e | ⟨ys, m⟩) - q
  · cases (show r = _ from q); simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  dsimp only at q ⊢
  rw [run_bind, run_done, Option.bind_eq_bind, Option.bind_some]
  split_ifs at q ⊢
  swap
  · rw [q]; simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨o, rfl, ho⟩ := q
  simp only [branch_ok, bind_tc_ok]
  refine Runs.step (spec_mono (Refine.Pingo.Kg.kid_spec o.deref) fun kid hk => ?_)
  rw [deref_val, ho] at hk
  simp only [branch_ok, bind_tc_ok, keygen.KeyGen.signed, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Nm.full_index, bind_assoc]
  refine Runs.step (spec_mono (hash_spec "pingo/enrol-identity" _ (by decide +kernel) (by decide) (by decide) _) fun y hy => ?_)
  refine Runs.step ?_; step with secret_spec hy 32#usize as ⟨id, hi⟩
  refine Runs.step ?_; step with certifies_spec kid k.i as ⟨v, hv⟩
  refine Runs.step ?_; step with h.draw_on 32#usize 4#u8 kid as ⟨z, hz⟩
  refine Runs.step (spec_mono (hC.sign id.val keygen.CONTEXT v.deref z.val) fun sg hs => ?_)
  rw [hi, deref_val, hv, hz, hk, h.i.1, show bytes keygen.CONTEXT.val = context by unfold keygen.CONTEXT; decide +kernel,
    show (List.map (bytes ·.val) (Array.make 1#usize [k.lasting.val.to_slice]).to_slice.val).flatten = s.lasting by simp [h.lasting.1]] at hs
  rw [run_bind, run_orElse, Option.bind_eq_bind, Option.bind_some]
  erw [← hs]
  rcases sg with _ | sg
  · simp only [core.option.Option.ok_or, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok]
  refine Runs.ok ⟨ho, rfl, ?_, by rw [hk]; rfl⟩
  have := steps_le s.k.x
  rw [← bytes_length, ho, recordText]
  simp only [List.length_append, putBits_length, List.sum_replicate, smul_eq_mul, recordOf, hashed_length, ← ll.2.2, ← ht.1, ← ht.2,
    ← h.setup.1.did, bytes_length, List.length_map, List.length_range]
  simp; omega

end Kg

end Refine.PingoHelped
