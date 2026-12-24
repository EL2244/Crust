import Refine.PingoHelped.Proof.Keys.Load
import Refine.Pingo.Proof.Steps.Roots
/-! # The relay of key generation -/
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

def Serves (r : keygen.Relay) (x : Plan) (n : ℕ) : Prop := (∃ did keys, IsSetup r.s x did keys) ∧ Dealt r.s x ∧ r.round.val = n
def singles (x : Plan) (n i : ℕ) : P (List Bytes) :=
  (range x.row.N).mapM fun j => if j ≠ i ∧ n < 2 then take (if n = 0 then 1600 + 32 * dealtTo x i j else 32) else pure []
def sorted (x : Plan) (n : ℕ) (m : Bytes) (i : ℕ) : P (Bytes × List Bytes) :=
  within m do pure (← take [64, 64, 64 + x.part, 64, 4627][n]!, ← singles x n i)
/-- Each list of e is that of a with the bytes of y behind it. -/
def Grown (N B : ℕ) (e : List (alloc.vec.Vec U8)) (a y : ℕ → Bytes) : Prop :=
  e.length = N ∧ ∀ j < N, (owned e)[j]! = a j ++ y j ∧ (y j).length ≤ B
theorem owned_get (e : List (alloc.vec.Vec U8)) (j : ℕ) (h : j < e.length) : (owned e)[j]! = bytes e[j].val := by
  rw [getElem!_pos _ _ (by simpa [owned] using h)]; simp [owned]
theorem snoc_get (ys : List Bytes) (v : Bytes) (j : ℕ) : (ys ++ [v])[j]! = if j = ys.length then v else ys[j]! := by
  rcases lt_trichotomy j ys.length with h | h | h
  · rw [if_neg h.ne, getElem!_pos _ _ (by simp; omega), List.getElem_append_left h, getElem!_pos ys j h]
  · simp [h]
  · rw [if_neg h.ne', getElem!_neg _ _ (by simp; omega), getElem!_neg _ _ (by omega)]

variable (hw : Words64) {R : keygen.Relay} {x : Plan} {n : ℕ} (h : Serves R x n) (i : Usize) (hi : i.val < x.row.N)
include hw h hi
theorem singles_runs {r s} (hr : Left r s) (each : Slice (alloc.vec.Vec U8)) (a) (he : Grown x.row.N 0 each.val a fun _ => [])
    (ha : ∀ j, (a j).length ≤ 2 ^ 40) : Runs (keygen.Relay.singles R i r each) (singles x n i.val s).run fun z y => match y with
      | .ok v => z.1 = .Ok () ∧ Left z.2.1 v.2 ∧ Grown x.row.N (2 ^ 31) z.2.2.val a (v.1[·]!)
      | .error e => z.1 = .Err e := by
  obtain ⟨⟨did, keys, st⟩, hd, hn⟩ := h
  have m64 := hw.max
  unfold keygen.Relay.singles keygen.Relay.singles_loop singles
  rw [show x.row.N = each.len.val by simp [he.1]]
  refine mapM_loop _ _ (fun ys s (z : pingo.wire.Reader × Slice (alloc.vec.Vec U8)) => Left z.1 s ∧ Grown x.row.N (2 ^ 31) z.2.val a (ys[·]!))
    _ each.len _ _ ⟨hr, he.1, fun j hj => ⟨(he.2 j hj).1, Nat.zero_le _⟩⟩ ?_ ?_
  · rintro j it it' ⟨r, e⟩ ys s hj q l ⟨q1, q2⟩
    have hj : j.val < x.row.N := by simpa [he.1] using hj
    have keep : Grown x.row.N (2 ^ 31) e.val a ((ys ++ [[]])[·]!) := ⟨q2.1, fun k hk => by
      have := q2.2 k hk
      dsimp only at this ⊢
      rw [snoc_get]; split
      · rename_i c; rwa [getElem!_neg ys _ (by omega)] at this
      · exact this⟩
    simp only [keygen.Relay.singles_loop.body, q, bind_tc_ok, uncurry_apply_pair]
    split
    swap
    · rw [if_neg fun c => by scalar_tac]; exact Runs.ok (y := Except.ok _) ⟨_, rfl, q1, keep⟩
    split
    swap
    · rw [if_neg fun c => by scalar_tac]; exact Runs.ok (y := Except.ok _) ⟨_, rfl, q1, keep⟩
    rw [if_pos (by scalar_tac)]
    have le : e.val.length = x.row.N := q2.1
    refine Runs.step ?_; step as ⟨vb, hv, hb⟩
    obtain ⟨v, back⟩ := vb
    dsimp only at hv hb
    simp only [uncurry_apply_pair]
    have one : keygen.Relay.single R i j ⦃ w => w.val = (if n = 0 then 1600 + 32 * dealtTo x i.val j.val else 32) ∧ w.val ≤ 2 ^ 31 ⦄ := by
      unfold keygen.Relay.single
      split
      · rw [if_pos (by scalar_tac)]; exact spec_mono (parcel_spec st i hi hd j hj) fun w e => by omega
      · rw [if_neg (by scalar_tac)]; simp
    refine Runs.step ?_; step with one as ⟨w, hw1, hw2⟩
    have := take_at q1 w _ hw1
    rw [← bind_pure (take _ s).run]
    refine this.bind (fun u r2 u' s2 _ ⟨e1, e2⟩ l2 _ => ?_) fun e _ _ => by
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨_, rfl, rfl⟩
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, append_eq, bind_assoc]
    have old := (q2.2 _ hj).1
    dsimp only at old
    rw [getElem!_neg ys _ (by omega), owned_get _ _ (by omega), ← hv, show (default : Bytes) = [] from rfl, List.append_nil] at old
    have lv : v.val.length ≤ 2 ^ 40 := by rw [← bytes_length, old]; exact ha _
    have lu : u.val.length ≤ 2 ^ 31 := by rw [← bytes_length, e1, e2]; omega
    refine Runs.some (spec_bind (extend_spec _ _ (by omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, l2, by simp [hb, le], fun k hk => ?_⟩)
    dsimp only
    rw [snoc_get, owned_get _ _ (by simp [hb]; omega), l]
    split
    · rename_i c; subst c
      refine ⟨?_, by rw [← e1, bytes_length]; exact lu⟩
      simp [hb, ho, bytes_append, old, e1]
    · rename_i c
      have := q2.2 k hk
      dsimp only at this
      rw [owned_get _ _ (by omega)] at this
      simpa [hb, List.getElem_set_ne (Ne.symm c)] using this
  · rintro it it' ⟨r, e⟩ ys s q - ⟨q1, q2⟩
    simp only [keygen.Relay.singles_loop.body, q, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, q1, by simpa [he.1] using q2⟩
theorem sort_runs (h5 : n < 5) (msg : Slice U8) (common : alloc.vec.Vec U8) (hc : common.length ≤ 2 ^ 40) (each : Slice (alloc.vec.Vec U8)) (a)
    (he : Grown x.row.N 0 each.val a fun _ => []) (ha : ∀ j, (a j).length ≤ 2 ^ 40) (m : Bytes) :
    Runs (keygen.Relay.sort R i msg common each) (sorted x n (bytes msg.val) i.val m).run fun z y => match y with
      | .ok v => z.1 = .Ok () ∧ v.2 = m ∧ bytes z.2.1.val = bytes common.val ++ v.1.1 ∧ v.1.1.length ≤ 8000 ∧ Grown x.row.N (2 ^ 31) z.2.2.val a (v.1.2[·]!)
      | .error e => z.1 = .Err e := by
  have ⟨⟨did, keys, st⟩, hd, hn⟩ := h
  have m64 := hw.max
  unfold keygen.Relay.sort sorted
  rw [Refine.Pingo.run_within, run_bind, Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc]
  refine Runs.step ?_; step with reader_new_spec msg as ⟨r, _, hr⟩
  refine Runs.step ?_; step with part_spec st as ⟨p, hp, lp⟩
  refine Runs.step ?_; step as ⟨e, he'⟩
  refine Runs.step ?_; step as ⟨w, ew⟩
  have hw' : w.val = [64, 64, 64 + x.part, 64, 4627][n]! ∧ w.val ≤ 8000 := by
    simp only [hn] at ew
    rw [ew]
    interval_cases n <;> simp [pingo.ext.SIGNATURE] <;> omega
  refine (take_at hr w _ hw'.1).bind (fun u r2 u' s2 _ ⟨e1, e2⟩ l2 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, append_eq, bind_assoc (m := Result), run_bind, Option.bind_eq_bind, Option.bind_assoc]
  have lu : u.val.length ≤ 8000 := by rw [← bytes_length, e1, e2]; omega
  refine Runs.step (spec_mono (extend_spec _ _ (by simp at hc ⊢; omega)) fun o ho => ?_)
  refine Runs.bind (singles_runs hw h i hi l2 each a he ha) ?_
  rintro ⟨z, r4, e4⟩ (e | v) - q
  · cases (show z = _ from q); simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨rfl, q1, q2⟩ := q
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_pure, Sto.run_pure', Option.bind_some, Function.comp]
  refine Runs.step ?_; step with done_spec q1 as ⟨d, hd⟩
  subst hd
  split
  · exact Runs.ok ⟨rfl, rfl, by rw [ho, bytes_append, e1], show u'.length ≤ _ by omega, q2⟩
  · exact Runs.ok rfl
omit h hi in
theorem replies_spec (c : Slice U8) (e : Slice (alloc.vec.Vec U8)) (hc : c.val.length ≤ 2 ^ 40) (he : ∀ v ∈ e.val, v.val.length ≤ 2 ^ 40) :
    keygen.Relay.replies c e ⦃ r => ∃ o, r = .Ok o ∧ owned o.val = (owned e.val).map (bytes c.val ++ ·) ⦄ := by
  have m64 := hw.max
  unfold keygen.Relay.replies keygen.Relay.replies_loop
  simp only [Mem.space_eq, branch_ok, bind_tc_ok]
  refine index_loop _ (fun t (o : alloc.vec.Vec (alloc.vec.Vec U8)) => owned o.val = ((owned e.val).take t).map (bytes c.val ++ ·))
    _ _ _ _ (by simp) rfl ?_ ?_
  · rintro j it it' o hj q p
    have hj : j.val < e.val.length := by simpa using hj
    have lo : o.val.length = j.val := by simpa [owned, hj.le] using congrArg List.length p
    have := e.property
    simp only [keygen.Relay.replies_loop.body, q, bind_tc_ok, uncurry_apply_pair, Mem.space_eq, branch_ok]
    step as ⟨v, hv⟩
    have lv : v.val.length ≤ 2 ^ 40 := he v (hv ▸ List.getElem_mem hj)
    step as ⟨t, _⟩
    refine spec_bind (extend_spec _ _ (by simp)) fun b1 h1 => ?_
    step as ⟨v', hv'⟩
    obtain rfl : v' = v := by rw [hv', hv]
    refine spec_bind (extend_spec _ _ (by simp [h1]; omega)) fun b2 h2 => ?_
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa [owned] using hj), List.map_append, ← p, ho']
    simp [owned, h2, h1, hv]
  · rintro it it' o q p
    simp only [keygen.Relay.replies_loop.body, q, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, _, rfl, by rwa [List.take_of_length_le (by simp [owned])] at p⟩
omit hi in
theorem round_runs (m : Slice (alloc.vec.Vec U8)) : Runs (keygen.Relay.impl.round R m) (forwarded x n (owned m.val) []).run fun a y =>
    Res (fun v z => owned v.val = z.1) a.1 y ∧ Serves a.2 x (if y.isOk then n + 1 else n) := by
  have ⟨⟨did, keys, st⟩, hd, hn⟩ := h
  have N := st.n
  have m64 := hw.max
  unfold keygen.Relay.impl.round forwarded
  rw [run_bind, run_need, Option.bind_eq_bind, Option.bind_some, show (owned m.val).length = m.val.length by simp [owned]]
  dsimp only
  split
  · rw [if_neg fun c => by scalar_tac]; exact Runs.ok ⟨rfl, h⟩
  split
  · rw [if_neg fun c => by scalar_tac]; exact Runs.ok ⟨rfl, h⟩
  have lm : m.val.length = x.row.N := by scalar_tac
  have h5 : n < 5 := by scalar_tac
  rw [if_pos ⟨lm, h5⟩]
  refine Runs.step (spec_mono (Mem.zeros_spec _ R.s.n (alloc.vec.Vec.new U8) (clone_new core.clone.CloneU8)) ?_)
  rintro _ ⟨each, rfl, he⟩
  simp only [branch_ok, lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair, run_bind]
  have all : Runs (keygen.Relay.sort_all R m (.new _) each.slice) ((range x.row.N).mapM (fun i => sorted x n (owned m.val)[i]! i) []).run fun z y =>
      match y with
      | .ok v => z.1 = .Ok () ∧ bytes z.2.1.val = v.1.flatMap (·.1) ∧ z.2.1.length ≤ 8000 * 25 ∧
          Grown x.row.N (2 ^ 31 * 25) z.2.2.val (fun _ => []) fun j => v.1.flatMap (·.2[j]!)
      | .error e => z.1 = .Err e := by
    unfold keygen.Relay.sort_all keygen.Relay.sort_all_loop
    rw [show range x.row.N = range m.len.val by simp [lm]]
    refine mapM_loop _ _ (fun ys _ (z : alloc.vec.Vec U8 × Slice (alloc.vec.Vec U8)) => bytes z.1.val = ys.flatMap (·.1) ∧ z.1.length ≤ 8000 * ys.length ∧
      Grown x.row.N (2 ^ 31 * ys.length) z.2.val (fun _ => []) fun j => ys.flatMap (·.2[j]!)) _ m.len _ _
      ⟨rfl, by simp, by simp [show each.slice.val = each.val from rfl, he, N.1], fun j hj => ⟨?_, by simp⟩⟩ ?_ ?_
    · rw [owned_get _ _ (by simp [show each.slice.val = each.val from rfl, he, N.1, hj])]; simp [show each.slice.val = each.val from rfl, he]
    · rintro i it it' ⟨c, e⟩ ys s hi q l ⟨q1, q2, q3⟩
      have hi : i.val < x.row.N := by simpa [lm] using hi
      dsimp only at q1 q2 q3
      simp only [keygen.Relay.sort_all_loop.body, q, bind_tc_ok, uncurry_apply_pair]
      refine Runs.step ?_; step as ⟨v, hv⟩
      rw [owned_get _ _ (by omega), ← hv, ← deref_val, ← bind_pure (sorted ..).run]
      refine Runs.bind (sort_runs hw h i hi h5 v.deref c (by omega) e (fun j => if j < x.row.N then ys.flatMap (·.2[j]!) else [])
        ⟨q3.1, fun j hj => ⟨by simpa [hj] using (q3.2 j hj).1, le_rfl⟩⟩ (fun j => ?_) s) ?_
      · split
        · have := (q3.2 j ‹_›).2; dsimp only at this; omega
        · simp
      rintro ⟨z, c1, e1⟩ (e | y) - p
      · cases (show z = _ from p); simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨_, rfl, rfl⟩
      obtain ⟨rfl, -, p1, p2, p3⟩ := p
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      refine Runs.ok ⟨_, rfl, by simp [p1, q1], ?_, p3.1, fun j hj => ?_⟩
      · have := congrArg List.length p1
        simp only [bytes_length, List.length_append, List.length_singleton, alloc.vec.Vec.length] at this q2 ⊢; omega
      · have := p3.2 j hj; have := (q3.2 j hj).2
        simp only [if_pos hj, List.flatMap_append, List.flatMap_singleton, List.length_append, List.length_singleton, List.nil_append] at *
        exact ⟨‹_ ∧ _›.1, by omega⟩
    · rintro it it' ⟨c, e⟩ ys s q l ⟨q1, q2, q3⟩
      have : ys.length ≤ 25 := by simp at l; omega
      simp only [keygen.Relay.sort_all_loop.body, q, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, rfl, q1, by dsimp only at q2 ⊢; omega, q3.1, fun j hj => ⟨(q3.2 j hj).1, by have := (q3.2 j hj).2; omega⟩⟩
  refine Runs.bind all ?_
  rintro ⟨z, c, e⟩ (e | y) - p
  · cases (show z = _ from p); simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨rfl, h⟩
  obtain ⟨rfl, p1, p2, p3⟩ := p
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_pure]
  dsimp only at p1 p2 p3
  refine Runs.some ?_
  have get (j) (hj : j < e.val.length) : bytes e.val[j].val = y.1.flatMap (·.2[j]!) ∧ e.val[j].val.length ≤ 2 ^ 31 * 25 := by
    obtain ⟨g1, g2⟩ := p3.2 j (p3.1 ▸ hj)
    rw [owned_get _ _ hj, List.nil_append] at g1
    exact ⟨g1, by rw [← bytes_length, g1]; exact g2⟩
  refine spec_bind (replies_spec hw _ _ (by simp at p2 ⊢; omega) fun v hv => ?_) ?_
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (show v ∈ e.val by rw [deref_val] at hv; exact hv)
    have := (get j hj).2
    omega
  rintro _ ⟨o, rfl, eo⟩
  have ho : owned o.val = (range x.row.N).map fun j => y.1.flatMap (·.1) ++ y.1.flatMap (·.2[j]!) := by
    rw [eo, deref_val, p1]
    refine List.ext_getElem (by simpa [owned] using p3.1) fun j h1 h2 => ?_
    have hj : j < e.val.length := by simpa [owned] using h1
    simpa [owned] using (get j hj).1
  simp only [branch_ok, bind_tc_ok]
  step as ⟨k, hk⟩
  exact ⟨ho, ⟨did, keys, st⟩, hd, by simp [Except.isOk, Except.toBool, hk, hn]⟩
omit hw h hi in
theorem relays : Relays := fun C hC hw => ⟨Serves, fun desc => by
  unfold keygen.Relay.new
  rw [← bind_pure (setup C (bytes desc.val) []).run]
  refine An.doing_bind (read_does hC hw desc) [] (fun s y ⟨h, h0⟩ => ?_) fun e => by simp only [branch_err, bind_tc_ok, residual_err]; exact err e
  simp only [branch_ok, bind_tc_ok]
  refine Runs.step (spec_mono (deal_spec hw h h0.2) ?_)
  rintro _ ⟨t, rfl, h1, h2⟩
  simp only [branch_ok, bind_tc_ok]
  exact Runs.ok ⟨⟨_, _, h1⟩, h2, rfl⟩, fun _ _ _ m h => round_runs hw h m⟩

end Kg

end Refine.PingoHelped
