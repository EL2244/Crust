import Refine.SeedEngineFirm.Proof.Prove.Star.Sums
/-! # The products on one right side of a star -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Prove.Stars
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Polys Refine.SeedEngine.Polys.Ring
open Finset hiding fold
open Refine.Mldsa (Gives)

/-- The left factor of lane j of the right side r. -/
def leftOf (y : Star) (w : List (Lam 17)) (r j : ℕ) : Lam 17 :=
  ((y.lefts.filter (·.2.1 = r)).map fun a => ∑ i ∈ range 256, y.lane w (a.1 + i) * turned a.2.2 j i).sum
/-- The same in group l, continued by one place. -/
def woundAt (y : Star) (w : List (Lam 17)) (r l k : ℕ) : Lam 17 :=
  (y.lefts.map fun a => if a.2.1 = r then wound (fun i => y.lane w (a.1 + i)) a.2.2 l k else 0).sum
theorem woundAt_end (y : Star) (w r l) : woundAt y w r l 256 = -woundAt y w r l 0 := by
  rw [woundAt, woundAt, ← neg_one_mul, ← List.sum_map_mul_left]
  exact congrArg _ (List.map_congr_left fun a _ => by split <;> simp [wound_end])
theorem left_wound (y : Star) (w r l) {k} (hk : k < 256) : leftOf y w r (256 * l + k) = woundAt y w r l k := by
  rw [leftOf, sum_kept y.lefts (·.2.1 = r), woundAt]
  simp only [wound_at _ _ _ hk]
theorem stepped_wound (y : Star) (w r l) {k} (hk : k < 256) :
    stepped y w r (256 * l + k) = woundAt y w r l k - w.getD 0 0 * woundAt y w r l (k + 1) := by
  rw [stepped, woundAt, woundAt, sub_eq_add_neg, ← neg_mul, ← List.sum_map_mul_left, ← List.sum_map_add]
  refine congrArg _ (List.map_congr_left fun a _ => ?_)
  split
  · rw [less_wound _ _ _ _ hk, neg_mul, sub_eq_add_neg]
  · simp

/-- What the unwinding gives under the factor o. -/
def unwound (y : Star) (w : List (Lam 17)) (o : Lam 17) (r j : ℕ) : Lam 17 :=
  leftOf y w r j + (1 - o * (1 + w.getD 0 0 ^ 256)) * w.getD 0 0 ^ (256 - j % 256) * leftOf y w r (j - j % 256)
theorem lend_range {T : Type} (v : alloc.vec.Vec T) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) v ⟨a, b⟩ ⦃ s back =>
      s.val = v.val.slice a.val b.val ∧ s.val.length = b.val - a.val ∧ ∀ t : Slice T, (back t).val = v.val.setSlice! a.val t.val ⦄ := by
  unfold alloc.vec.Vec.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ v.slice hab hb) ?_
  rintro ⟨s, back⟩ ⟨e, l, eb⟩
  exact (spec_ok _).2 ⟨e, l, fun t => by dsimp only; rw [vec_mk_val, eb]; simp; rfl⟩

theorem unwind_all (W : Words64) (I : Law) {y : Star} {w z ω powers} (hb : Weighted y.m w ⟨z, ω, powers⟩) (hw : 0 < w.length) (o : lam.Lam)
    (r : ℕ) {old} (v : alloc.vec.Vec lam.Lam) (first n : Usize) (hf : first.val = old.length)
    (hl : old.length + 256 * n.val < 2 ^ 40) (hv : v.val.map (elL 17) = old ++ (List.range (256 * n.val)).map (stepped y w r)) :
    check.prove.Star.side_loop1 ⟨0#usize, n⟩ z ω powers o v first ⦃ u =>
      u.val.map (elL 17) = old ++ (List.range (256 * n.val)).map (unwound y w (elL 17 o) r) ⦄ := by
  have lv : v.val.length = old.length + 256 * n.val := by simpa using congrArg List.length hv
  have read (f : ℕ → Lam 17) (j) : (old ++ (List.range (256 * n.val)).map f).getD j 0 =
      if j < old.length then old.getD j 0 else if j - old.length < 256 * n.val then f (j - old.length) else 0 := by
    split
    · next c => exact List.getD_append _ _ _ _ c
    · next c => rw [List.getD_append_right _ _ _ _ (by omega), Check.Proof.getD_range_map]
  unfold check.prove.Star.side_loop1
  refine index_loop _ (fun l (u : alloc.vec.Vec lam.Lam) => u.val.length = v.val.length ∧ ∀ j, rd (elL 17) u.val j =
    if old.length ≤ j ∧ j < old.length + 256 * l then unwound y w (elL 17 o) r (j - old.length) else rd (elL 17) v.val j) _ _ _ _ (by simp)
    ⟨rfl, fun j => by rw [if_neg (by simp)]⟩ ?_ ?_
  · rintro l it it' u hl' nx ⟨k1, k2⟩
    simp only [check.prove.Star.side_loop1.body, nx, bind_tc_ok]
    refine spec_bind (mul_ok W _ _ (by simp; omega)) fun i ei => spec_bind (add_ok W _ _ (by simp at ei; omega)) fun a ea => ?_
    refine spec_bind (add_ok W _ _ (by simp; omega)) fun i2 e2 => spec_bind (mul_ok W _ _ (by simp at e2 ⊢; omega)) fun i3 e3 => ?_
    refine spec_bind (add_ok W _ _ (by simp at e2 e3; omega)) fun c ec => ?_
    have ea : a.val = old.length + 256 * l.val := by simp at ei; omega
    have ec : c.val = a.val + 256 := by simp at e2 e3; omega
    refine spec_bind (lend_range u a c (by omega) (by omega)) ?_
    rintro ⟨t, back⟩ ⟨ht, lt, hback⟩
    refine spec_bind (unwind_spec I hb hw t o (fun k => woundAt y w r l.val k + (1 - elL 17 o * (1 + w.getD 0 0 ^ 256)) * w.getD 0 0 ^ (256 - k) *
      woundAt y w r l.val 0) (by omega) (fun k hk => ?_) (by
        rw [telescope (w.getD 0 0) (fun k => woundAt y w r l.val k + (1 - elL 17 o * (1 + w.getD 0 0 ^ 256)) * w.getD 0 0 ^ (256 - k) *
          woundAt y w r l.val 0) 256, woundAt_end]
        simp only [Nat.sub_self, Nat.sub_zero]; ring)) fun q hq =>
      (spec_ok _).2 ⟨_, rfl, by rw [hback, ← k1]; simp, fun j => ?_⟩
    · rw [ht, rd_slice, if_pos (by omega), k2, if_neg (by omega), ← rd_getD, hv, read, if_neg (by omega), if_pos (by omega),
        show a.val + k - old.length = 256 * l.val + k by omega, stepped_wound _ _ _ _ hk, show 256 - k = 256 - (k + 1) + 1 by omega]
      ring
    · rw [hback, rd_setSlice _ _ _ _ (by omega), hq.1]
      split
      · next g =>
        rw [hq.2 _ (by omega), if_pos (by omega), ← left_wound _ _ _ _ (by omega), ← left_wound _ _ _ _ (by omega), unwound,
          show 256 * l.val + (j - a.val) = j - old.length by omega, show (j - old.length) % 256 = j - a.val by omega,
          show j - old.length - (j - a.val) = 256 * l.val + 0 by omega]
      · next g => rw [k2]; exact if_congr (by omega) rfl rfl
  · rintro it it' u nx ⟨k1, k2⟩
    simp only [check.prove.Star.side_loop1.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, Check.Proof.ext_getD (by simp [k1, lv]) fun j hj => ?_⟩
    have hj : j < old.length + 256 * n.val := by simpa [k1, lv] using hj
    rw [rd_getD, k2, read, ← rd_getD, hv, read]
    by_cases g : j < old.length
    · rw [if_neg (by omega), if_pos g, if_pos g]
    · rw [if_pos (by omega), if_neg g, if_pos (by omega)]

variable (W : Words64) (I : Law) {s : check.prove.Star} {y : Star} (h : IsStar s y) (fine : y.Ok)
  (hs : y.lin.length + y.rights.flatten.length + (y.lefts.map (·.2.2.length)).sum < cap) {w : List (Lam 17)} {b : check.prove.Weights}
  (hb : Weighted y.m w b) (hw : w.length = 1 + upto y.lin.length 256)
include W I h fine hs hb hw

theorem side_spec (o : lam.Lam) (r : Usize) {x} (hx : At y.rights r.val x)
    (c : check.prove.Pile lam.Lam) (hl : c.x.val.length + x.length < 2 ^ 40) (hl' : c.y.val.length = c.x.val.length) :
    check.prove.Star.side s b o r c ⦃ u => u.x.val.map (elL 17) = c.x.val.map (elL 17) ++ (List.range x.length).map (unwound y w (elL 17 o) r.val) ∧
      u.y.val.map (elL 17) = c.y.val.map (elL 17) ++ x ∧ u.z = c.z ⦄ := by
  obtain ⟨em, m2, m8, -⟩ := small_facts h.1
  obtain ⟨right, hr, pr⟩ := rel_at h.2.2.2.flip hx
  obtain ⟨n, hn⟩ := (fine.2.2.2.1 x hx.mem).2
  have lz : b.z.val.length = y.m := by simpa using congrArg List.length hb.z
  unfold check.prove.Star.side check.prove.Star.side_loop0
  refine vec_then hr (spec_bind (div_ok _ _ (by omega)) fun len el => ?_)
  rw [vec_len_val, em, Points.div pr (by omega)] at el
  refine spec_bind (zero_ev (x := genL 17) laws32) fun a ha => spec_bind (copies_ok _ a (poly_clone laws32 a) _) fun sum hsum => ?_
  refine spec_bind (narrow_spec W _ (by simp; omega)) fun plain hp => spec_bind (lend_vec _) ?_
  rintro ⟨t, back⟩ ⟨ht, hback⟩
  rw [deref_val, hb.z] at hp
  refine spec_bind (steps_spec W h fine hs hb hw r hx t (by simp [ht, hsum, el])) fun u hu => ?_
  refine spec_bind (Pₘ := fun q => q.1.val.map (elL 17) = c.x.val.map (elL 17) ++ (List.range x.length).map (stepped y w r.val) ∧
    q.2.1.val.map (elL 17) = c.y.val.map (elL 17) ++ x) (index_loop _ (fun k (q : alloc.vec.Vec lam.Lam × alloc.vec.Vec lam.Lam ×
      alloc.vec.Vec (Ring.Poly U32)) => q.1.val.map (elL 17) = c.x.val.map (elL 17) ++ (List.range k).map (stepped y w r.val) ∧
      q.2.1.val.map (elL 17) = c.y.val.map (elL 17) ++ x.take k ∧ q.2.2.val.length = x.length ∧
      ∀ j, k ≤ j → j < x.length → rd short q.2.2.val j = stepped y w r.val j) _ _ _ _ (by simp)
    ⟨by simp, by simp, by simp [hback, hu.1], fun j _ hj => by
      dsimp only; rw [hback, hu.2 j hj, ht, hsum, rd_replicate _ ha, zero_add]⟩ ?_ ?_) ?_
  · rintro j it it' ⟨v1, v2, q⟩ hj nx ⟨k1, k2, k3, k4⟩
    dsimp only at k1 k2 k3 k4
    have l1 : v1.val.length = c.x.val.length + j.val := by simpa using congrArg List.length k1
    have l2 : v2.val.length ≤ c.y.val.length + j.val := by have := congrArg List.length k2; simp at this; omega
    simp only [check.prove.Star.side_loop0.body, nx, bind_tc_ok]
    refine spec_bind (vec_at q j (by omega)) fun p hp' => spec_bind (of17 p) fun l hl => spec_bind (push_ok W v1 l (by omega)) fun v3 h3 => ?_
    refine spec_bind (zero_ev (x := genL 17) laws32) fun a1 h1 => spec_bind (vec_lend q j (by omega)) ?_
    rintro ⟨_, put⟩ ⟨-, hput⟩
    refine spec_bind (vec_lend _ j (by rw [hput, List.length_set]; omega)) ?_
    rintro ⟨a2, put1⟩ ⟨h2, hput1⟩
    rw [hput] at h2 hput1
    obtain rfl : a2 = a1 := At.eq h2 (List.getElem?_set_self (by omega))
    refine vec_then hr (spec_bind (weighted_spec (s := 1) (by omega) a2 _ _ j false (by simpa [Function.comp_def] using hp) ((deref_val right).symm ▸ pr) (by omega))
      fun a3 h3' => ?_)
    refine vec_then (a := a3) (by rw [hput1]; exact List.getElem?_set_self (by simp; omega)) (spec_bind (of17 a3) fun l1' hl1 => ?_)
    refine spec_bind (push_ok W v2 l1' (by omega)) fun v5 h5 => (spec_ok _).2 ⟨_, rfl, ?_, ?_, by simp [hput1, k3], fun i hi hi' => ?_⟩ <;> dsimp only
    · rw [h3, List.map_append, k1, List.range_succ, List.map_append, List.append_assoc, List.map_singleton, List.map_singleton, hl, ← hp'.rd short,
        k4 _ le_rfl (by omega)]
    · rw [h5, List.map_append, k2, List.append_assoc, List.map_singleton, hl1, h3', show short a2 = 0 from h1, List.take_add_one,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j.val < x.length by omega)]
      simp
    · rw [hput1, rd_set, if_neg (by omega), rd_set, if_neg (by omega), k4 i (by omega) hi']
  · rintro it it' ⟨v1, v2, q⟩ nx ⟨k1, k2, -⟩
    simp only [check.prove.Star.side_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, el ▸ k1, by simpa [el] using k2⟩
  rintro ⟨v1, v2, q⟩ ⟨k1, k2⟩
  refine spec_bind (wipe_polys laws32 q) fun _ _ => spec_bind (div_ok _ _ (by simp)) fun g eg => ?_
  have eg : 256 * g.val = x.length := by simp at eg; omega
  exact spec_bind (unwind_all W I hb (by omega) o r.val v1 _ g (by simp) (by simp; omega) (eg ▸ k1)) fun v3 h3 =>
    (spec_ok _).2 ⟨eg ▸ h3, k2, rfl⟩

end Refine.SeedEngineFirm.Prove.Stars
