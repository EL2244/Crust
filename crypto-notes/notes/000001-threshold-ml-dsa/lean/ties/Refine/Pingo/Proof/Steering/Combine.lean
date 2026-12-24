import Refine.Pingo.Statement.Steering
import Refine.Pingo.Proof.Steering.Base
import Refine.Pingo.Proof.Steps.Answer.Respond
import Refine.Pingo.Proof.Bodies
import Refine.Mldsa.Proof.Verify
import Refine.Mldsa.Proof.Exact
/-! # Combine -/
noncomputable section
namespace Refine.Pingo.St
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo ControlFlow
open Common (Bytes Fq q sampleInBall)
open _root_.Pingo
open _root_.JointTest (offsetVec)
open Refine.Mldsa (Poly Red rq used)
open Refine.Glaze (Runs)
open Refine.Glaze.Ans (get_set)
open Fips204 (real ml65)
open An
variable {Γ : Family}
theorem ball_after (X : Fips204.Xof) (ct : Bytes) (k : Fin 256) : sampleInBall (X.out ct) k = (Fips204.ballAfter 49 (X.H ct) 256).1 k := by
  have l : (List.ofFn (X.out ct)).drop 8 = (List.range' 8 (256 - 8)).map (X.H ct) :=
    List.ext_getElem (by rw [List.length_drop, List.length_ofFn, List.length_map, List.length_range'])
      fun i _ _ => by
        simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_map, List.getElem_range', Fips204.Xof.out, one_mul]
  unfold Common.sampleInBall Fips204.ballAfter
  rw [l]
  generalize (List.range' 8 (256 - 8)).map (X.H ct) = L
  refine congrArg (fun f => (List.foldl f ((fun _ => 0 : ℕ → ℤ), 256 - 49) L).1 k) ?_
  funext ⟨c, i⟩ j
  unfold Fips204.ballStep
  by_cases h : i < 256 ∧ j.val ≤ i
  · have e2 : X.out ct (Fin.ofNat 256 ((i - 207) / 8)) = X.H ct ((i - (256 - 49)) / 8) :=
      congrArg (X.H ct) (Nat.mod_eq_of_lt (by omega))
    simp only [if_pos h, e2]
  · simp only [h, if_false]
theorem after_weight (tau n : ℕ) (x : ℕ → Fin 256) : (∀ k, ((Fips204.ballAfter tau x n).1 k).natAbs ≤ 1) ∧
    ∑ k ∈ Finset.range 256, ((Fips204.ballAfter tau x n).1 k).natAbs + (256 - tau) = (Fips204.ballAfter tau x n).2 :=
  Fips204.ballStep_weight tau x ((List.range' 8 (n - 8)).map x) (fun _ => 0, 256 - tau) (by simp) (by simp) (by simp)
section
attribute [local irreducible] Common.sampleInBall Fips204.ballAfter Mldsa.ballLoop
theorem ball_out (X : Fips204.Xof) (ct : Bytes) : (Mldsa.ballLoop X used 49 ct).1 = Vector.ofFn (sampleInBall (X.out ct)) :=
  Vector.ext fun k hk => by
    rw [Vector.getElem_ofFn, ball_after]
    exact (Mldsa.ballLoop_after (X := X) (b := used) (rho := ct) (by norm_num)).2 ⟨k, hk⟩
theorem ball_ends (X : Fips204.Xof) (ct : Bytes) (h : ∑ k, sampleInBall (X.out ct) k ^ 2 = 49) : (Mldsa.ballLoop X used 49 ct).2 = 256 := by
  rw [(Mldsa.ballLoop_after (X := X) (b := used) (rho := ct) (tau := 49) (by norm_num)).1]
  obtain ⟨w1, ws⟩ := after_weight 49 256 (X.H ct)
  have : ∑ k : Fin 256, sampleInBall (X.out ct) k ^ 2 = ∑ k : Fin 256, (((Fips204.ballAfter 49 (X.H ct) 256).1 k).natAbs : ℤ) :=
    Finset.sum_congr rfl fun k _ => by
      rw [ball_after]
      have := w1 k
      generalize (Fips204.ballAfter 49 (X.H ct) 256).1 k = z at this
      obtain rfl | rfl | rfl : z = -1 ∨ z = 0 ∨ z = 1 := by omega
      all_goals rfl
  rw [this, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range fun k => ((Fips204.ballAfter 49 (X.H ct) 256).1 k).natAbs] at h
  show (Fips204.ballAfter 49 _ 256).2 = 256
  omega
theorem ballLoop_eq (ct : Bytes) : (Mldsa.ballLoop real used 49 ct).1 = Vector.ofFn (sampleInBall (shake ct)) := ball_out real ct
end

/-- The words hold n keys. -/
def Keys (l : List field.Fe) (n : ℕ) (g : ℕ → F) : Prop := l.length = n ∧ ∀ m < n, Is l[m]! (g m)
theorem parts_runs {r s} (h : Left r s) (keys : Slice field.Fe) (n g) (hk : Keys keys.val n g) :
    Runs (coordinator.add_parts r keys) (many n element' s).run fun a y => match a.1, y with
      | .Ok _, .ok v => Left a.2.1 v.2 ∧ Keys a.2.2.val n fun m => g m + v.1[m]!
      | .Err e, .error e' => e = e'
      | _, _ => False := by
  unfold coordinator.add_parts coordinator.add_parts_loop
  obtain rfl : n = keys.len.val := hk.1.symm
  refine mapM_loop _ _ (fun ys s (x : wire.Reader × Slice field.Fe) => Left x.1 s ∧ Keys x.2.val keys.len.val fun m => g m + ys[m]!)
    _ _ _ s ⟨h, hk.1, fun m hm => ⟨(hk.2 m hm).1, (hk.2 m hm).2.trans (add_zero _).symm⟩⟩ ?_ ?_
  · rintro k it it' ⟨r1, out⟩ ys s hi e hl ⟨h2, h3⟩
    dsimp only at h2 h3
    simp only [coordinator.add_parts_loop.body, e, bind_tc_ok, uncurry_apply_pair, rds out k (h3.1 ▸ hi)]
    rw [← Option.map_id' (x := (element' s).run)]
    refine (field_reads h2).map (fun u r' v s' b1 b2 b3 _ => ?_) fun e r' b1 => ?_
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      have a := h3.2 _ hi
      step with add_spec _ u a.1 b2.1 as ⟨w, hw⟩
      have := h3.1
      step as ⟨o, ho⟩
      refine ⟨_, rfl, b3, by simp [ho, h3.1], fun m hm => ?_⟩
      dsimp only
      rw [ho, Slice.set_val_eq, get_set _ _ _ _ (by omega)]
      split_ifs with c
      · rw [a.2, b2.2] at hw
        dsimp only at hw
        rw [getElem!_neg ys _ (by omega), show (default : F) = 0 from rfl, add_zero] at hw
        rw [c, getElem!_pos (ys ++ [v]) _ (by simp; omega), List.getElem_append_right (by omega)]
        simpa only [hl, Nat.sub_self, List.getElem_cons_zero] using hw
      · have e : (ys ++ [v])[m]! = ys[m]! := by
          by_cases d : m < ys.length
          · rw [getElem!_pos (ys ++ [v]) _ (by simp; omega), List.getElem_append_left d, getElem!_pos ys m d]
          · rw [getElem!_neg (ys ++ [v]) _ (by simp; omega), getElem!_neg ys _ d]
        rw [e]; exact h3.2 m hm
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
      exact ⟨_, rfl, rfl⟩
  · rintro it it' ⟨r1, out⟩ ys s e hl h
    simp only [coordinator.add_parts_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩

theorem response_spec (v : Slice U32) (hv : v.val.length = 1280) (z : Slice Poly) (Z) (hz : Five z.val Z) :
    coordinator.add_response v z ⦃ r z' => if ∀ x ∈ nats v.val, x < q then r = .Ok () ∧ Five z'.val (Z + fun i => (((nats v.val)[i.val]! : ℕ) : Fq))
      else r = .Err .Malformed ⦄ := by
  unfold coordinator.add_response coordinator.add_response_loop
  have get (n : ℕ) (hn : n < 1280) : (nats v.val)[n]! = (v.val[n]!).val := by
    rw [getElem!_pos (nats v.val) _ (by simp; omega), getElem!_pos v.val _ (by omega)]; simp [nats]
  refine loop.spec_decr_nat (fun y : Span × Slice Poly => 1280 - y.1.start.val) (fun y : Span × Slice Poly => y.1.end.val = 1280 ∧ y.1.start.val ≤ 1280 ∧ (∀ n < y.1.start.val, (v.val[n]!).val < q) ∧
    Five y.2.val (Z + fun i => if i.val < y.1.start.val then (((nats v.val)[i.val]! : ℕ) : Fq) else 0)) _ _ _ ?_ ⟨by simp [hv], by simp, by simp, by simpa [← Pi.zero_def] using hz⟩
  rintro ⟨it, u⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
  simp only [coordinator.add_response_loop.body, e, bind_tc_ok, uncurry_apply_pair]
  split_ifs at e1 with c
  · obtain ⟨rfl, e3⟩ := e1
    generalize it.start = x at *
    have hx : x.val < 1280 := by omega
    simp only [rds v x (by omega), bind_tc_ok]
    split <;> rename_i d
    · have d : q ≤ (v.val[x.val]!).val := by simpa [mldsa.ring.Q] using d
      refine (spec_ok _).2 ((if_neg fun a => ?_).mpr rfl)
      have := a _ (List.getElem_mem (l := nats v.val) (n := x.val) (by simp; omega))
      rw [← getElem!_pos, get _ hx] at this; omega
    · have d : (v.val[x.val]!).val < q := by simpa [mldsa.ring.Q] using d
      step as ⟨i, ei⟩
      step as ⟨j, ej⟩
      have l5 := h4.1
      rw [rds u i (by omega), bind_tc_ok, rd (N := 256#usize) _ j (by simp; omega), bind_tc_ok]
      step with Mldsa.add_spec _ _ (h4.2.1.2 i.val (by omega) j.val (by omega)) d as ⟨w, w1, w2⟩
      step as ⟨i', ei'⟩
      step as ⟨j', ej'⟩
      obtain rfl : i = i' := by scalar_tac
      obtain rfl : j = j' := by scalar_tac
      step as ⟨a, back, ea, eb⟩
      rw [upd (N := 256#usize) _ j _ (by simp; omega), bind_tc_ok]
      have g := poked_get (N := 256#usize) u.val (r := i.val) (i := j) w (by omega) (by simp; omega)
      have eu : (back (a.set j w)).val = poked u.val i.val j w := by rw [eb, ea, poked, Slice.set_val_eq, getElem!_pos]
      refine (spec_ok _).2 ⟨by dsimp only; rw [e2]; exact h1, by dsimp only; omega, fun n hn => ?_, five_of (by rw [eu, poked_length, l5]) fun m => ⟨fun k hk => ?_, fun k => ?_⟩, by dsimp only; omega⟩
      · by_cases c : n = x.val
        · rw [c]; exact d
        · exact h3 n (by dsimp only at hn; omega)
      · rw [eu, g]; split_ifs
        exacts [w1, h4.2.1.2 m m.2 k hk]
      · have old := flat_at u.val m k
        have pv : (finProdFinEquiv (m, k)).val = k.val + 256 * m.val := rfl
        rw [h4.2.2, Pi.add_apply] at old
        have := k.2
        dsimp only
        rw [eu, g, Pi.add_apply, e3]
        split_ifs with c1 c2 c3 <;> try omega
        · rw [if_neg (by omega), add_zero] at old
          rw [w2, old, pv, get _ (by omega), ← c1.1, ← c1.2, show k.val + 256 * m.val = x.val by omega]
        · rw [← old, if_pos (by omega)]
        · rw [← old, if_neg (by omega)]
  · obtain ⟨rfl, -⟩ := e1
    refine (spec_ok _).2 ((if_pos fun y hy => ?_).mpr ⟨rfl, ?_⟩)
    · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hy
      rw [← getElem!_pos, get _ (by simpa [hv] using hn)]; exact h3 n (by simp [hv] at hn; omega)
    · simpa only [show ∀ i : Fin (5 * 256), i.val < it.start.val from fun i => by omega, if_true] using h4

/-- The reading of one reply. -/
def reply (n : ℕ) (act : Prop) : P (List F × Common.Vec 5 Fq) := do
  let keys ← many n element'
  let z ← if act then do
      let v ← orElse .Malformed (getBits (.replicate 1280 23) (← take 3680))
      need (∀ x ∈ v, x < Common.q) .Malformed
      pure fun i : Fin (5 * 256) => (v[i.val]! : Fq)
    else pure 0
  pure (keys, z)
theorem reply_runs (hw : Words64) (x : Slice U8) (a : Bool) (act : Prop) (ha : a = true ↔ act) (keys : Slice field.Fe) (n g) (hk : Keys keys.val n g)
    (z : Slice Poly) (Z) (hz : Five z.val Z) (s) : Runs (coordinator.add_reply x a keys z) (within (bytes x.val) (reply n act) s).run fun r y =>
      Res (fun _ v => Keys r.2.1.val n (fun m => g m + v.1.1[m]!) ∧ Five r.2.2.val (Z + v.1.2) ∧ v.2 = s) r.1 y := by
  unfold coordinator.add_reply
  refine Glaze.Runs.step (spec_mono (reader_new_spec x) fun r hr => ?_)
  have fin (r : wire.Reader) (t) (h : Left r t) (k : Slice field.Fe) (w : Slice Poly) (v : List F × Common.Vec 5 Fq) (h1 : Keys k.val n fun m => g m + v.1[m]!)
      (h2 : Five w.val (Z + v.2)) : (do let r7 ← wire.Reader.done r; ok (r7, k, w)) ⦃ r => Res (fun _ v => Keys r.2.1.val n (fun m => g m + v.1.1[m]!) ∧
        Five r.2.2.val (Z + v.1.2) ∧ v.2 = s) r.1 (if t = [] then .ok (v, s) else .error .Malformed) ⦄ := by
    step with done_spec h as ⟨d, hd⟩
    rw [hd]; split_ifs
    exacts [⟨h1, h2, rfl⟩, rfl]
  rw [Pingo.run_within, reply, run_bind, Option.bind_eq_bind, Option.map_bind]
  refine Glaze.Runs.bind (parts_runs hr.2 keys n g hk) ?_
  rintro ⟨_ | e, r2, k1⟩ (e' | ⟨ks, t⟩) - h <;> try exact h.elim
  · obtain ⟨h1, h2⟩ := h
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Function.comp]
    by_cases c : act
    · rw [if_pos (ha.2 c), if_pos c]
      have resp : names.RESPONSE ⦃ i => i.val = 3680 ⦄ := by unfold names.RESPONSE; step*
      refine Glaze.Runs.step (spec_mono resp fun i hi => ?_)
      simp only [run_bind, run_take, run_orElse, run_need, run_pure, Option.bind_eq_bind, Option.bind_some]
      refine Glaze.Runs.step (spec_mono (take_spec h1 i) ?_)
      rintro ⟨r3, r4⟩ ⟨-, h3⟩
      rw [hi] at h3
      split_ifs at h3 ⊢ with d
      · obtain ⟨⟨b, rfl, eb⟩, h4⟩ : (∃ b, r3 = .Ok b ∧ bytes b.val = t.take 3680) ∧ Left r4 (t.drop 3680) := by
          rcases r3 with b | e
          exacts [⟨⟨b, rfl, h3.1⟩, h3.2⟩, h3.1.elim]
        simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
        refine Glaze.Runs.step ?_
        step as ⟨i1, e1⟩
        refine Glaze.Runs.step (spec_mono (unpack_spec hw 23#u32 (by simp) b i1 (by omega)) fun r5 h5 => ?_)
        rw [e1, eb, show (23#u32).val = 23 from rfl] at h5
        rcases e : getBits (.replicate 1280 23) (t.take 3680) with _ | v <;> rw [e] at h5 <;> rcases r5 with u | e5 <;> try exact h5.elim
        · cases (show e5 = .Malformed from h5)
          simp only [branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
        · obtain rfl : nats u.val = v := h5
          have lu : u.val.length = 1280 := by have := (getBits_some e).2.1; rwa [List.length_replicate, nats, List.length_map] at this
          simp only [branch_ok, bind_tc_ok, Option.elim, Option.bind_eq_bind, Option.bind_some]
          refine Glaze.Runs.step (spec_mono (response_spec u.deref (by rw [deref_val, lu]) z Z hz) ?_)
          rintro ⟨r6, z1⟩ h6
          rw [deref_val] at h6
          split_ifs at h6 ⊢
          · obtain ⟨rfl, h7⟩ := h6
            simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
            exact fin r4 _ h4 k1 z1 (ks, _) h2 h7
          · subst h6
            simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
      · obtain rfl : r3 = .Err .Malformed := h3.1
        simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
    · rw [if_neg (mt ha.1 c), if_neg c]
      exact fin r2 t h1 k1 z (ks, 0) h2 (by simpa using hz)
  · cases (show e = e' from h)
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl

theorem replies_runs (hw : Words64) {d : params.Derived} (hd : OnRow d Γ.row) (j : Place Γ) (b : ℕ) (turn : Usize) (ht : turn.val = b % Γ.turns)
    (x : Slice (alloc.vec.Vec U8)) (hx : x.val.length = Γ.row.T) (keys : Slice field.Fe) (n) (hk : Keys keys.val n 0) (z : Slice Poly) (hz : Five z.val 0) (s) :
    Runs (coordinator.add_replies d.row turn x keys z) ((List.finRange Γ.row.T).mapM (fun p => within (owned x.val)[p.val]! (reply n (Γ.Active b p))) s).run fun r y =>
      Res (fun _ v => Keys r.2.1.val n (fun m => (v.1.map (·.1[m]!)).sum) ∧ Five r.2.2.val (v.1.map (·.2)).sum) r.1 y := by
  unfold coordinator.add_replies coordinator.add_replies_loop
  refine map_loop _ _ _ (fun l _ (u : Slice field.Fe × Slice Poly) => Keys u.1.val n (fun m => (l.map (·.1[m]!)).sum) ∧ Five u.2.val (l.map (·.2)).sum)
    _ _ hd.1.T _ _ ⟨hk, hz⟩ ?_ ?_
  · rintro p hp it it' ⟨k, w⟩ l s e - ⟨h1, h2⟩
    simp only [coordinator.add_replies_loop.body, e, bind_tc_ok, uncurry_apply_pair, rds x p (by omega)]
    refine Glaze.Runs.step (spec_mono (slot_spec hd j turn (ht ▸ Nat.mod_lt _ (Nm.turns_pos hd).1) ⟨p.val, hp⟩ p rfl) fun o ho => ?_)
    have ev : (owned x.val)[p.val]! = bytes (alloc.vec.Vec.deref x.val[p.val]!).val := by
      rw [getElem!_pos _ _ (by simp [owned]; omega), getElem!_pos x.val _ (by omega)]; simp [owned]
    rw [ev, ← bind_some (within _ _ s).run]
    refine Glaze.Runs.bind (reply_runs hw _ _ _ (ho.1.trans (by simp only [ht, Family.Active, seat_mod])) k n _ h1 w _ h2 s) ?_
    rintro ⟨_ | e, k1, w1⟩ (e' | v) - h <;> try exact h.elim
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      exact Glaze.Runs.ok ⟨_, rfl, by simpa only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] using And.intro h.1 h.2.1⟩
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok ⟨_, rfl, h⟩
  · rintro it it' ⟨k, w⟩ l s e - h
    simp only [coordinator.add_replies_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩

theorem unlock_spec (hw : Words64) {d : params.Derived} (hd : OnRow d Γ.row) (j : Place Γ) (b : ℕ) (party : Place Γ → ℕ) (set act : alloc.vec.Vec Usize)
    (hs : nats set.val = List.ofFn party) (ha : nats act.val = List.ofFn fun a => (Γ.seat j b a).val) (vw : Digest) (keys : alloc.vec.Vec field.Fe) (g)
    (hk : Keys keys.val (Γ.row.f + 1) g) (z : alloc.vec.Vec Poly) (Z) (hz : Five z.val Z) :
    coordinator.Coordinator.answered_loop0 ⟨0#usize, keys.len⟩ set vw keys z act ⦃ r =>
      Five r.val (Z - ∑ a : Slot Γ with Keeps a, vector (lockOf (bytes vw.val) (party (Γ.seat j b a)) (g a.val)) 0) ⦄ := by
  have big := hd.bounds.sizes.active.1
  unfold coordinator.Coordinator.answered_loop0
  refine index_loop _ (fun m (r : alloc.vec.Vec Poly) => Five r.val (Z - ∑ a : Slot Γ with a.val < m, vector (lockOf (bytes vw.val) (party (Γ.seat j b a)) (g a.val)) 0))
    _ _ _ _ (by simp) (by simpa using hz) ?_ ?_
  · intro m it it' r hm e h
    have hm : m.val < Γ.row.f + 1 := by simpa [hk.1] using hm
    have la : act.val.length = Γ.row.active := by simpa using congrArg List.length ha
    have ls : set.val.length = Γ.row.T := by simpa using congrArg List.length hs
    have v1 : (act.val[m.val]!).val = Γ.seat j b ⟨m.val, by omega⟩ := by
      rw [getElem!_pos act.val _ (by omega)]; exact seat_at ha ⟨m.val, by omega⟩ (by dsimp only; omega)
    have lt := (Γ.seat j b ⟨m.val, by omega⟩).2
    have v2 : (set.val[(act.val[m.val]!).val]!).val = party (Γ.seat j b ⟨m.val, by omega⟩) := by
      have := congrArg (·[(Γ.seat j b ⟨m.val, by omega⟩).val]!) hs
      simp only [ofFn_bang] at this
      rw [v1, ← this, getElem!_pos set.val _ (by omega), getElem!_pos (nats set.val) _ (by simp; omega)]; simp [nats]
    simp only [coordinator.Coordinator.answered_loop0.body, e, bind_tc_ok, uncurry_apply_pair, rdv act m (by omega), rdv set _ (by omega : (act.val[m.val]!).val < _),
      rdv keys m (hk.1 ▸ hm), lift, alloc.vec.Vec.deref_mut]
    step with lock_spec (laws hw) vw _ _ (hk.2 _ hm).1 as ⟨s, hs'⟩
    step with shift_spec s false _ hs' h.1 h.2.1 as ⟨_, u, _, u1, u2, u3⟩
    refine ⟨_, rfl, u1, u2, ?_⟩
    rw [show Finset.univ.filter (fun a : Slot Γ => a.val < m.val + 1) = insert ⟨m.val, by omega⟩ (Finset.univ.filter fun a : Slot Γ => a.val < m.val) from
      Finset.ext fun a => by simp [Fin.ext_iff]; omega, Finset.sum_insert (by simp), add_comm, ← sub_sub, ← h.2.2, ← v2, ← (hk.2 _ hm).2]
    exact u3
  · intro it it' r e h
    simp only [coordinator.Coordinator.answered_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [Finset.filter_congr (q := Keeps) fun a _ => by rw [show keys.len.val = Γ.row.f + 1 by simp [hk.1]]; exact Nat.lt_succ_iff] at h

theorem sum_spec (u z : alloc.vec.Vec Poly) (U Z) (hu : Five u.val U) (hz : Five z.val Z) (c : Poly) (y : Fin 256 → ℤ) (hc : Red c)
    (ec : ∀ k : Fin 256, ((c.val[k.val]!).val : Fq) = y k) (s : alloc.vec.Vec (Std.Array I64 256#usize)) (O : Common.Vec 5 ℤ) (hO : ∀ i, |O i| ≤ 1)
    (hs : s.val.length = 5 ∧ ∀ (l : Fin 5) (i : Fin 256), ((s.val[l.val]!).val[i.val]!).val = O (finProdFinEquiv (l, i))) :
    coordinator.Coordinator.answered_loop1 ⟨0#usize, 5#usize⟩ u z c s ⦃ r => r.val.length = 5 ∧ ∀ (l : Fin 5) (i : Fin 256),
      ((r.val[l.val]!).val[i.val]!).val = Common.modpm ((Common.modq O + Z - Common.scale y U : Common.Vec 5 Fq) (finProdFinEquiv (l, i))).val q ⦄ := by
  generalize hT : (Common.modq O + Z - Common.scale y U : Common.Vec 5 Fq) = T
  unfold coordinator.Coordinator.answered_loop1
  refine index_loop _ (fun n (w : alloc.vec.Vec Poly × alloc.vec.Vec (Std.Array I64 256#usize)) => w.1.val.length = 5 ∧ (∀ l, n ≤ l → w.1.val[l]! = z.val[l]!) ∧
    w.2.val.length = 5 ∧ ∀ (l : Fin 5) (i : Fin 256), ((w.2.val[l.val]!).val[i.val]!).val =
      if l.val < n then Common.modpm (T (finProdFinEquiv (l, i))).val q else O (finProdFinEquiv (l, i))) _ _ _ _ (by simp) ⟨hz.1, fun _ _ => rfl, hs.1, by simpa using hs.2⟩ ?_ ?_
  · rintro l it it' ⟨w, t⟩ hl e ⟨a1, a2, a3, a4⟩
    have hl : l.val < 5 := hl
    dsimp only at a1 a2 a3 a4
    simp only [coordinator.Coordinator.answered_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, back, ea, eb⟩
    rw [← getElem!_pos, a2 _ le_rfl] at ea
    have := hu.1
    step as ⟨f, ef⟩
    rw [← getElem!_pos] at ef
    step with Mldsa.multiply_spec c f hc (ef ▸ hu.2.1.2 _ hl) as ⟨p, p1, p2⟩
    step with Mldsa.sub_assign_spec a p (ea ▸ hz.2.1.2 _ hl) p1 as ⟨a', r1, r2⟩
    have ew : (back a').val[l.val]! = a' := by rw [eb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega), if_pos rfl]
    have val (i : Fin 256) : ((a'.val[i.val]!).val : Fq) = (Z - Common.scale y U : Common.Vec 5 Fq) (finProdFinEquiv (⟨l.val, hl⟩, i)) := by
      have := congrArg (·.get i) r2
      simp only [Mldsa.rq_get] at this
      rw [Pi.sub_apply, ← hz.2.2, flat_at, ← hu.2.2, ← product_at c f y ec _ ⟨l.val, hl⟩ ef i, ← p2, ← ea]
      refine this.trans ?_
      show (Vector.zipWith _ _ _)[i.val] = _
      rw [Vector.getElem_zipWith, Mldsa.rq_get, rq, rq, Vector.getElem_ofFn, Vector.getElem_ofFn]; rfl
    have inner : coordinator.Coordinator.answered_loop1_loop0 ⟨0#usize, 256#usize⟩ (back a') t l ⦃ v => v.val.length = 5 ∧ ∀ (m : Fin 5) (i : Fin 256),
        ((v.val[m.val]!).val[i.val]!).val = if m.val < l.val + 1 then Common.modpm (T (finProdFinEquiv (m, i))).val q else O (finProdFinEquiv (m, i)) ⦄ := by
      unfold coordinator.Coordinator.answered_loop1_loop0
      refine index_loop _ (fun n (v : alloc.vec.Vec (Std.Array I64 256#usize)) => v.val.length = 5 ∧ ∀ (m : Fin 5) (i : Fin 256), ((v.val[m.val]!).val[i.val]!).val =
        if m.val < l.val ∨ m.val = l.val ∧ i.val < n then Common.modpm (T (finProdFinEquiv (m, i))).val q else O (finProdFinEquiv (m, i))) _ _ _ _ (by simp)
        ⟨a3, by simpa using a4⟩ ?_ ?_
      · rintro i it it' v hi e ⟨b1, b2⟩
        have hi : i.val < 256 := hi
        have g := b2 ⟨l.val, hl⟩ ⟨i.val, hi⟩
        rw [if_neg (by simp)] at g
        have g2 := val ⟨i.val, hi⟩
        have g3 := r1 i.val hi
        have g4 := abs_le.1 (hO (finProdFinEquiv (⟨l.val, hl⟩, ⟨i.val, hi⟩)))
        have g5 : T (finProdFinEquiv (⟨l.val, hl⟩, ⟨i.val, hi⟩)) = (O (finProdFinEquiv (⟨l.val, hl⟩, ⟨i.val, hi⟩)) : ℤ) + ((a'.val[i.val]!).val : Fq) := by
          rw [← hT, g2, add_sub_assoc]; rfl
        obtain ⟨bk, x1, y1⟩ := poke_vec v l (by omega)
        simp only [coordinator.Coordinator.answered_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair, rdv v l (by omega),
          rdv (back a') l (by simp [eb]; omega), ew, lift]
        rw [rd (N := 256#usize) _ i hi, bind_tc_ok, rd (N := 256#usize) _ i hi, bind_tc_ok]
        dsimp only at g
        generalize (v.val[l.val]!).val[i.val]! = s0 at g
        generalize a'.val[i.val]! = z0 at g3 g5
        have c0 := Glaze.Steer.hcast32 z0
        generalize UScalar.hcast .I64 z0 = z1 at c0
        have q0 : q = 8380417 := rfl
        step as ⟨s1, e1⟩
        step with Glaze.Steer.rem_euclid_spec s1 params.Q (by simp [params.Q]) as ⟨s2, e2⟩
        rw [show params.Q.val = 8380417 by simp [params.Q]] at e2
        have c2 : ((IScalar.hcast .U32 s2).val : ℤ) = s2.val := by rw [IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
        generalize IScalar.hcast .U32 s2 = s3 at c2
        step with Mldsa.centre_spec s3 (by omega) as ⟨s4, e4⟩
        rw [x1, bind_tc_ok, uncurry_apply_pair, upd (N := 256#usize) _ i _ hi, bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, by rw [y1, poked_length, b1], fun m k => ?_⟩
        rw [y1, poked_get (N := 256#usize) _ _ (by omega) hi]
        by_cases c : m.val = l.val ∧ k.val = i.val
        · obtain rfl : m = ⟨l.val, hl⟩ := Fin.ext c.1
          obtain rfl : k = ⟨i.val, hi⟩ := Fin.ext c.2
          rw [if_pos c, if_pos (.inr ⟨rfl, Nat.lt_succ_self _⟩), show (IScalar.cast .I64 s4).val = s4.val by scalar_tac, e4, g5, ← g, ← Int.cast_natCast (R := Fq) z0.val, ← Int.cast_add, Glaze.Play.cast_val, c2, e2, e1, c0]
          rfl
        · rw [if_neg c, b2]; congr 1; exact propext (by omega)
      · rintro it it' v e ⟨b1, b2⟩
        simp only [coordinator.Coordinator.answered_loop1_loop0.body, e, bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, b1, fun m k => ?_⟩
        rw [b2]; congr 1; have : k.val < (256#usize).val := k.2; exact propext (by omega)
    refine spec_bind inner fun v hv => (spec_ok _).2 ⟨_, rfl, by simp [eb, a1], fun k hk => ?_, hv⟩
    rw [eb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega), if_neg (by omega)]; exact a2 k (by omega)
  · rintro it it' ⟨w, t⟩ e ⟨-, -, a3, a4⟩
    simp only [coordinator.Coordinator.answered_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a3, fun l i => (a4 l i).trans (if_pos l.2)⟩

theorem accepts {A : Vector (Vector Fips204.Rq 5) 6} {pk ct mu σ : Bytes} {Z W} (lp : pk.length = ml65.pkLen)
    (h : some σ = Mldsa.assembleOn ml65 A (.ofFn (sampleInBall (shake ct))) pk ct Z W) (hA : A ∈ Fips204.expandA ml65 real used (Fips204.pkDecode ml65 pk).1)
    (hct : ct = real.h (mu ++ Fips204.w1Encode ml65 W) 48) : (∀ v ∈ Fips204.verifyMu ml65 real used pk mu σ, v = true) ∧
    (∑ k, sampleInBall (shake ct) k ^ 2 = 49 → Fips204.verifyMu ml65 real used pk mu σ = some true) := by
  have st : Fips204.Stock ml65 := Mldsa.par_stock .MlDsa65
  have lc : ct.length = ml65.lambda / 4 := by rw [hct]; exact Fips204.h_length _ _
  rw [← ballLoop_eq] at h
  cases hc : Fips204.sampleInBall ml65 real used ct with
  | some c =>
    have ec : (Mldsa.ballLoop real used 49 ct).1 = c := by
      rw [Mldsa.sampleInBall_total] at hc
      split at hc
      · exact Option.some.inj hc
      · cases hc
    have : Fips204.assemble ml65 real used pk ct Z W = some σ := by rw [Mldsa.Verifier.assemble_some hA hc rfl, h, ← ec, Mldsa.assembleOn]
    rw [Fips204.assembleSound ml65 st _ _ _ mu _ _ _ _ lp hct this]
    exact ⟨fun v hv => (Option.some.inj hv).symm, fun _ => rfl⟩
  | none =>
    refine ⟨fun v hv => ?_, fun w => absurd hc (by rw [Mldsa.sampleInBall_total, if_pos (ball_ends real ct w)]; nofun)⟩
    rw [Mldsa.assembleOn] at h
    split at h
    · rename_i ok
      obtain ⟨hl, hd⟩ := Fips204.sigDecode_sigEncode st _ _ _ lc (Fips204.centre_within st ok.2.1) ok.2.2
      rw [Option.some.inj h, Fips204.verifyMu_eq, if_neg (by push Not; exact ⟨lp, hl⟩), hd] at hv
      simp only [Option.elim_some, show Fips204.expandA ml65 real used (Fips204.pkDecode ml65 pk).1 = some A from hA, hc,
        Option.bind_some, Option.bind_none] at hv
      cases hv
    · cases h

theorem finish65 (hw : Words64) {g : key.Group} {A u} (hv : Verifies g A u) (pick : Pick) (h2 : pick.w1.length = 6) (w : alloc.vec.Vec (Std.Array I64 256#usize))
    (T : Common.Vec 5 Fq) (h : w.val.length = 5 ∧ ∀ (l : Fin 5) (i : Fin 256), ((w.val[l.val]!).val[i.val]!).val = Common.modpm (T (finProdFinEquiv (l, i))).val q) :
    glaze.fips.Public.finish g.public pick.c_tilde.to_slice w.deref pick.w1.deref ⦃ r => r.map Glaze.text = Mldsa.assembleOn ml65 A
      (.ofFn (sampleInBall (shake ((bytes pick.c_tilde.val).take 48)))) (bytes g.public.pk.val) ((bytes pick.c_tilde.val).take 48) (polys T) (Mldsa.vi pick.w1.val 6) ⦄ := by
  refine spec_mono (Glaze.Comb.finish_spec hw g.public .MlDsa65 (hv.format.trans (by simp [params.FORMAT])) A _ _ _ _ (polys T) hv.matrix hv.t1.1 hv.t1.2
    (by simp) (by rw [deref_val]; exact h.1.ge) (fun l hl => ?_) (by rw [deref_val]; exact h2.ge)) fun r hr => ?_
  · rw [deref_val]
    exact Vector.ext fun i hi => by simp only [Glaze.ip, Mldsa.centre1, polys, Vector.getElem_ofFn, Vector.getElem_map]; exact h.2 ⟨l, hl⟩ ⟨i, hi⟩
  · rw [to_slice_val, deref_val] at hr
    rw [← ballLoop_eq]
    exact hr.trans (Mldsa.assembleOn_centre1 (P := ml65) A rfl _ _ _ _)
theorem offset_small (o i) : |offsetVec o i| ≤ 1 := by unfold offsetVec; split_ifs <;> decide
set_option maxHeartbeats 800000 in
theorem combines : Combines := by
  intro hw Γ j party co s A u x g pk hd hv hs
  refine ⟨fun e => by simp only [coordinator.Coordinator.answered, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, e], ?_⟩
  intro pick call o e h1 h2 h3 ct c
  have tp := (Nm.turns_pos hd).1
  have hf := hd.1.f
  have bd := hd.bounds.sizes.corrupt
  have big := usize_big
  have lo : (owned x.val).length = x.val.length := by simp [owned]
  simp only [coordinator.Coordinator.answered, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, e, uncurry_apply_pair, unlocked, run_bind, run_need,
    Option.bind_eq_bind, Option.bind_some, lift, alloc.vec.Vec.deref_mut]
  split <;> rename_i d
  · rw [if_neg fun z => by simp [UScalar.eq_equiv, show co.group.val.d.row.t.val = _ from hd.1.T, ← z, lo] at d]
    exact Glaze.Runs.ok rfl
  have hx : x.val.length = Γ.row.T := by simpa [UScalar.eq_equiv, show co.group.val.d.row.t.val = _ from hd.1.T] using d
  rw [if_pos (lo.trans hx)]
  refine Glaze.Runs.step (spec_mono (Usize.add_spec (x := g.d.row.f) (y := 1#usize) (by simp; omega)) fun n hn => ?_)
  have hn : n.val = Γ.row.f + 1 := by rw [hn, hf]; rfl
  refine Glaze.Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ n (fe_clone _)) fun k ⟨k1, k2⟩ => ?_)
  refine Glaze.Runs.step (spec_mono (Glaze.Steer.rows_spec core.clone.CloneU32 (fun _ => rfl) 0#u32 5#usize) fun z ⟨z1, z2⟩ => ?_)
  refine Glaze.Runs.step (spec_mono (turns_spec hd) fun t ht => ?_)
  refine Glaze.Runs.step (spec_mono (Usize.rem_spec s.block.b (y := t) (by omega)) fun tn htn => ?_)
  rw [ht] at htn
  refine Glaze.Runs.bind (replies_runs hw hd j s.block.b.val tn htn x hx _ (Γ.row.f + 1) ⟨k2.trans hn, fun m hm => ?_⟩ _
    (five_of (z := z.val) z1 fun m => ⟨fun i hi => by rw [z2 m m.2 i hi]; decide, fun i => by rw [z2 m m.2 i i.2]; simp⟩) []) ?_
  · show Is k.val[m]! 0
    rw [k1, getElem!_pos _ _ (by simp; omega), List.getElem_replicate]; exact zero_is
  rintro ⟨_ | e, k', z'⟩ (e' | v) - h <;> try exact h.elim
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_pure, coordinator.Coordinator.actives, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_assoc]
  show _ ⦃ _ ⦄
  step with turns_spec hd as ⟨t', ht'⟩
  step as ⟨n', hn'⟩
  step with actives_spec hd j n' (by rw [hn', ht']; exact Nat.mod_lt _ tp) as ⟨act, ha⟩
  simp only [hn', ht', seat_mod] at ha
  step with unlock_spec hw hd j _ party co.set act hs ha s.view ⟨k'⟩ _ h.1 ⟨z'⟩ _ h.2 as ⟨z2, hz⟩
  step with challenge_spec pick.c_tilde.to_slice (by simp) as ⟨ch, _, c1, c2, _⟩
  rw [to_slice_val] at c2
  obtain ⟨o1, o2⟩ := Prod.mk.inj h3
  step with Glaze.Comb.offset_spec params.FORMAT pick (o1 ▸ ZMod.val_lt _) (by have := o.2.2; omega) as ⟨su, s1, s2⟩
  have fm : params.FORMAT = .MlDsa65 := by simp [params.FORMAT]
  rw [fm] at s1 s2
  step with sum_spec g.fraction z2 u _ hv.fraction hz ch c c1 c2 su (offsetVec o) (offset_small o) ⟨s1, fun l i => by
    rw [s2 l l.2 i i.2]
    simp only [Glaze.Pick.shift, Glaze.pickOf, h1, Option.map_none, Glaze.offset, o1, o2, offsetVec, Fips204.Ntt.divNat_pair, Fips204.Ntt.modNat_pair, Fin.ext_iff]
    have := i.2; have := ZMod.val_lt o.1
    split_ifs <;> first | rfl | (simp at * <;> omega)⟩ as ⟨w, w1, w2⟩
  refine spec_bind (finish65 hw hv pick h2 w _ ⟨w1, w2⟩) fun r hr => (spec_ok _).2 ?_
  exact ⟨hr, fun σ hσ mu hA hc => (accepts (by simpa [pk] using hv.pk) (by rw [← hr, show r = some σ from hσ]; rfl) hA hc).2⟩

end Refine.Pingo.St
