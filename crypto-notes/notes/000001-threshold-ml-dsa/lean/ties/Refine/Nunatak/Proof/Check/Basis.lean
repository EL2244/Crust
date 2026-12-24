import Refine.Nunatak.Proof.Check.Base
/-! # Interpolation: the basis, dot products and evaluation -/
noncomputable section
namespace Refine.Nunatak.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust Refine.Mldsa Finset
open _root_.Nunatak.Engine.Check (rel width blocks count offset vecAt IsNode lag ext takeAt block least before)

variable {F B : Type} {fi : nunatak.field.Field F B} {R : Reading F B}
variable (L : Laws fi R)
include L
omit L in
/-- One place changes. -/
theorem Held.put {l : List F} {n j U U'} {x : F} (h : Held R l n U) (hj : j < n) (a : R.wf x) (b : R.val x = U' j)
    (c : ∀ i < n, i ≠ j → U i = U' i) : Held R (l.set j x) n U' := ⟨by simp [h.1], h.2.1.set a _, fun i hi => by
  rw [rd_set (h.1 ▸ hj)]; split
  · rename_i e; rw [b, e]
  · rename_i e; rw [h.2.2 i hi, c i hi e]⟩
theorem invert_loop0 (v : Slice F) (w : Wf R v.val) (a : F) (wa : R.wf a) (ha : R.val a = 1) (n : Usize)
    (hn : n.val = v.val.length) : nunatak.proof.invert_all_loop0 fi ⟨0#usize, n⟩ v (alloc.vec.Vec.with_capacity F n) a ⦃ b x =>
      Held R b.val n.val (fun k => ∏ j ∈ range k, rd R v.val j) ∧ R.wf x ∧ R.val x = ∏ j ∈ range n.val, rd R v.val j ⦄ := by
  have mul := L.mul
  have get := @slice_at F B R
  unfold nunatak.proof.invert_all_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec F × F) => Held R s.1.val k (fun k => ∏ j ∈ range k, rd R v.val j) ∧
    R.wf s.2 ∧ R.val s.2 = ∏ j ∈ range k, rd R v.val j) _ _ _ _ (by simp) ⟨.nil _, wa, by simpa using ha⟩ ?_ ?_
  · rintro i it it' ⟨o, x⟩ hi e ⟨h, wx, hx⟩
    simp only [nunatak.proof.invert_all_loop0.body, e, bind_tc_ok]
    have := h.1
    step as ⟨o', ho⟩
    step with get as ⟨t, wt, ht⟩
    step with mul as ⟨y, wy, hy⟩
    exact ⟨_, rfl, ho ▸ h.concat wx hx, wy, by rw [hy, hx, ht, prod_range_succ]⟩
  · rintro it it' ⟨o, x⟩ e h
    simp only [nunatak.proof.invert_all_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩
theorem invert_loop1 (v : Slice F) (w : Wf R v.val) (nz : ∀ i < v.val.length, rd R v.val i ≠ 0) (n : Usize)
    (hn : n.val = v.val.length) (b : alloc.vec.Vec F) (hb : Held R b.val n.val fun k => ∏ j ∈ range k, rd R v.val j)
    (x : F) (wx : R.wf x) (hx : R.val x = (∏ j ∈ range n.val, rd R v.val j)⁻¹) :
    nunatak.proof.invert_all_loop1 fi ⟨0#usize, n⟩ v n b x ⦃ r => Held R r.val n.val fun i => (rd R v.val i)⁻¹ ⦄ := by
  have mul := L.mul
  have get := @slice_at F B R
  have getv := @vec_get F B R
  unfold nunatak.proof.invert_all_loop1
  refine index_loop _ (fun k (s : Slice F × F) => Held R s.1.val n.val
      (fun j => if n.val - k ≤ j then (rd R v.val j)⁻¹ else rd R v.val j) ∧
    R.wf s.2 ∧ R.val s.2 = (∏ j ∈ range (n.val - k), rd R v.val j)⁻¹) _ _ _ _ (by simp)
    ⟨⟨hn.symm, w, fun i hi => (if_neg (by simp; omega)).symm⟩, wx, by simpa using hx⟩ ?_ ?_
  · rintro i it it' ⟨o, y⟩ hi e ⟨⟨h1, h2, h3⟩, wy, hy⟩
    simp only [nunatak.proof.invert_all_loop1.body, e, bind_tc_ok]
    obtain ⟨b1, b2, b3⟩ := hb
    dsimp only at h1 h2 h3 wy hy
    step as ⟨i1, hi1⟩
    step as ⟨k, hk⟩
    have lk : k.val < n.val := by omega
    have ek : n.val - i.val = k.val + 1 := by omega
    step with getv as ⟨t, wt, ht⟩
    step with mul as ⟨t1, w1, e1⟩
    step with get as ⟨t2, w2, e2⟩
    step with mul as ⟨z, wz, ez⟩
    step as ⟨s, hs⟩
    have vk : rd R o.val k.val = rd R v.val k.val := by rw [h3 _ lk, if_neg (by omega)]
    have nk := nz k.val (by omega)
    have np : ∏ j ∈ range k.val, rd R v.val j ≠ 0 := prod_ne_zero_iff.2 fun j hj => nz j (by have := mem_range.1 hj; omega)
    rw [ek, prod_range_succ] at hy
    refine ⟨_, rfl, ?_, wz, ?_⟩
    · dsimp only
      rw [hs, Slice.set_val_eq]
      refine Held.put ⟨h1, h2, h3⟩ lk w1 ?_ fun j _ c => if_congr (by omega) rfl rfl
      rw [if_pos (by omega), e1, hy, ht, b3 _ lk]; field_simp
    · dsimp only
      rw [ez, hy, e2, vk, show n.val - (i.val + 1) = k.val by omega]; field_simp
  · rintro it it' ⟨o, y⟩ e h
    simp only [nunatak.proof.invert_all_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, h.1.congr fun j _ => by simp⟩
theorem invert_all_spec (v : Slice F) (w : Wf R v.val) (nz : ∀ i < v.val.length, rd R v.val i ≠ 0) (pos : 0 < v.val.length) :
    nunatak.proof.invert_all fi v ⦃ r => Held R r.val v.val.length fun i => (rd R v.val i)⁻¹ ⦄ := by
  have one := L.one
  have inv := L.inv
  have l0 := invert_loop0 L v w
  have l1 := invert_loop1 L v w nz
  unfold nunatak.proof.invert_all
  step with one as ⟨a, wa, ha⟩
  step with l0 as ⟨b, x, hb, wx, hx⟩
  step with inv as ⟨y, wy, hy⟩
  exact l1 _ rfl b hb y wy (by rw [hy, hx])

theorem dot_spec (a b : Slice F) (h : b.val.length ≤ a.val.length) (wa : Wf R a.val) (wb : Wf R b.val) :
    nunatak.proof.dot fi a b ⦃ x => R.wf x ∧ R.val x = ∑ k ∈ range b.val.length, rd R a.val k * rd R b.val k ⦄ := by
  have zero := L.zero
  have mul := L.mul
  have add := L.add
  have get := @slice_at F B R
  unfold nunatak.proof.dot nunatak.proof.dot_loop
  step with zero as ⟨s, ws, hs⟩
  refine index_loop _ (fun k (x : F) => R.wf x ∧ R.val x = ∑ j ∈ range k, rd R a.val j * rd R b.val j) _ _ _ _ (by simp)
    ⟨ws, by simpa using hs⟩ ?_ ?_
  · rintro i it it' x hi e ⟨wx, hx⟩
    simp only [nunatak.proof.dot_loop.body, e, bind_tc_ok]
    have hi : i.val < b.val.length := by simpa using hi
    step with get as ⟨t, wt, ht⟩
    step with get as ⟨t1, w1, e1⟩
    step with mul as ⟨t2, w2, e2⟩
    step with add as ⟨y, wy, hy⟩
    exact ⟨_, rfl, wy, by rw [hy, hx, e2, ht, e1, sum_range_succ]⟩
  · rintro it it' x e h
    simp only [nunatak.proof.dot_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

theorem fold_inner (v c : Slice F) (b k : Usize) (o : alloc.vec.Vec F) (U : ℕ → R.E) (hk : k.val < c.val.length)
    (h : v.val.length = c.val.length * b.val) (wv : Wf R v.val) (wc : Wf R c.val) (ho : Held R o.val b.val U) :
    nunatak.proof.fold_loop0_loop0 fi ⟨0#usize, b⟩ v c b o k ⦃ r =>
      Held R r.val b.val fun i => U i + rd R c.val k.val * rd R v.val (k.val * b.val + i) ⦄ := by
  have mul := L.mul
  have add := L.add
  have get := @slice_at F B R
  have getv := @vec_get F B R
  unfold nunatak.proof.fold_loop0_loop0
  refine index_loop _ (fun j (x : alloc.vec.Vec F) => Held R x.val b.val fun i =>
    if i < j then U i + rd R c.val k.val * rd R v.val (k.val * b.val + i) else U i) _ _ _ _ (by simp)
    (ho.congr fun _ _ => by simp) ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2, h3⟩
    simp only [nunatak.proof.fold_loop0_loop0.body, e, bind_tc_ok]
    have top : k.val * b.val + i.val < v.val.length := by
      rw [h]; exact lt_of_lt_of_le (Nat.add_lt_add_left hi _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk)
    have := v.property
    step with getv as ⟨t, wt, ht⟩
    step with get as ⟨t1, w1, e1⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with get as ⟨t2, w2, e2⟩
    step with mul as ⟨t3, w3, e3⟩
    step with add as ⟨t4, w4, e4⟩
    step as ⟨y, back, hy, hback⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq]
    refine Held.put ⟨h1, h2, h3⟩ hi w4 ?_ fun j _ c => if_congr (by omega) rfl rfl
    simp only [e4, ht, e3, e1, e2, h3 _ hi, hi2, hi1, Nat.lt_succ_self, Nat.lt_irrefl, if_true, if_false]
  · rintro it it' x e h
    simp only [nunatak.proof.fold_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h.congr fun _ hi => if_pos hi⟩
theorem fold_spec (v c : Slice F) (b : ℕ) (pos : 0 < c.val.length) (h : v.val.length = c.val.length * b) (wv : Wf R v.val)
    (wc : Wf R c.val) : nunatak.proof.fold fi v c ⦃ r => Held R r.val b fun i =>
      ∑ k ∈ range c.val.length, rd R c.val k * rd R v.val (k * b + i) ⦄ := by
  have zeros := zeros_spec L
  have inner := fold_inner L v c
  unfold nunatak.proof.fold nunatak.proof.fold_loop0
  step as ⟨n, hn⟩
  obtain rfl : b = n.val := by
    rw [hn]; simp only [Slice.len_val, Slice.length, h]; rw [Nat.mul_div_cancel_left _ pos]
  step with zeros as ⟨o, ho⟩
  refine index_loop _ (fun j (x : alloc.vec.Vec F) => Held R x.val n.val fun i =>
    ∑ k ∈ range j, rd R c.val k * rd R v.val (k * n.val + i)) _ _ _ _ (by simp) (ho.congr fun _ _ => by simp) ?_ ?_
  · rintro i it it' x hi e hx
    simp only [nunatak.proof.fold_loop0.body, e, bind_tc_ok]
    refine spec_bind (inner n i x _ (by simpa using hi) h wv wc hx) fun y hy => ?_
    exact .ret ⟨_, rfl, hy.congr fun _ _ => (sum_range_succ _ _).symm⟩
  · rintro it it' x e hx
    simp only [nunatak.proof.fold_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, hx⟩

theorem den_inner (lo : U32) (n k : Usize) (top : lo.val + n.val ≤ 2 ^ 16) (hk : k.val < n.val) (d : F) (wd : R.wf d)
    (hd : R.val d = 1) : nunatak.proof.basis_loop0_loop0 fi ⟨0#usize, n⟩ lo k d ⦃ x => R.wf x ∧
      R.val x = ∏ m ∈ range n.val, if m = k.val then 1 else R.nd (lo.val + k.val) - R.nd (lo.val + m) ⦄ := by
  have mul := L.mul
  have sub := L.sub
  have node := L.node
  unfold nunatak.proof.basis_loop0_loop0
  refine index_loop _ (fun j (x : F) => R.wf x ∧
    R.val x = ∏ m ∈ range j, if m = k.val then 1 else R.nd (lo.val + k.val) - R.nd (lo.val + m)) _ _ _ _ (by simp)
    ⟨wd, by simpa using hd⟩ ?_ ?_
  · rintro i it it' x hi e ⟨wx, hx⟩
    simp only [nunatak.proof.basis_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · rename_i c
      have c : i.val ≠ k.val := by simpa using c
      step as ⟨a, ha⟩
      have ea : a.val = k.val := by rw [ha]; scalar_tac
      step as ⟨a1, h1⟩
      step with node as ⟨t, wt, ht⟩
      step as ⟨b, hb⟩
      have eb : b.val = i.val := by rw [hb]; scalar_tac
      step as ⟨b1, h2⟩
      step with node as ⟨t1, w1, e1⟩
      step with sub as ⟨t2, w2, e2⟩
      step with mul as ⟨y, wy, hy⟩
      exact ⟨_, rfl, wy, by rw [hy, hx, e2, ht, e1, h1, h2, ea, eb, prod_range_succ, if_neg c]⟩
    · rename_i c
      have c : i.val = k.val := by simpa using c
      exact .ret ⟨_, rfl, wx, by rw [hx, prod_range_succ, if_pos c, mul_one]⟩
  · rintro it it' x e h
    simp only [nunatak.proof.basis_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩
theorem den_loop (lo : U32) (n : Usize) (top : lo.val + n.val ≤ 2 ^ 16) :
    nunatak.proof.basis_loop0 fi ⟨0#usize, n⟩ lo n (alloc.vec.Vec.with_capacity F n) ⦃ r => Held R r.val n.val fun k =>
      ∏ m ∈ range n.val, if m = k then 1 else R.nd (lo.val + k) - R.nd (lo.val + m) ⦄ := by
  have one := L.one
  have inner := den_inner L lo n
  unfold nunatak.proof.basis_loop0
  refine index_loop _ (fun j (o : alloc.vec.Vec F) => Held R o.val j fun k =>
    ∏ m ∈ range n.val, if m = k then 1 else R.nd (lo.val + k) - R.nd (lo.val + m)) _ _ _ _ (by simp) (.nil _) ?_ ?_
  · rintro i it it' o hi e h
    simp only [nunatak.proof.basis_loop0.body, e, bind_tc_ok]
    have := h.1
    step with one as ⟨d, wd, hd⟩
    step with inner as ⟨x, wx, hx⟩
    step as ⟨o', ho⟩
    exact ⟨_, rfl, ho ▸ h.concat wx hx⟩
  · rintro it it' x e h
    simp only [nunatak.proof.basis_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩
theorem after_loop (lo : U32) (z : F) (n : Usize) (top : lo.val + n.val ≤ 2 ^ 16) (w : R.wf z) (o : alloc.vec.Vec F)
    (ho : Held R o.val n.val fun _ => 0) (a : F) (wa : R.wf a) (ha : R.val a = 1) :
    nunatak.proof.basis_loop1 fi ⟨0#usize, n⟩ lo z n o a ⦃ r => Held R r.val n.val fun k =>
      ∏ m ∈ Ico (k + 1) n.val, (R.val z - R.nd (lo.val + m)) ⦄ := by
  have mul := L.mul
  have sub := L.sub
  have node := L.node
  unfold nunatak.proof.basis_loop1
  refine index_loop _ (fun j (s : alloc.vec.Vec F × F) => Held R s.1.val n.val
      (fun k => if n.val - j ≤ k then ∏ m ∈ Ico (k + 1) n.val, (R.val z - R.nd (lo.val + m)) else 0) ∧
    R.wf s.2 ∧ R.val s.2 = ∏ m ∈ Ico (n.val - j) n.val, (R.val z - R.nd (lo.val + m))) _ _ _ _ (by simp)
    ⟨ho.congr fun i hi => (if_neg (by simp; omega)).symm, wa, by simpa using ha⟩ ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi e ⟨⟨h1, h2, h3⟩, wy, hy⟩
    simp only [nunatak.proof.basis_loop1.body, e, bind_tc_ok]
    dsimp only at h1 h2 h3 wy hy
    step as ⟨i1, hi1⟩
    step as ⟨k, hk⟩
    have lk : k.val < n.val := by omega
    have ek : n.val - i.val = k.val + 1 := by omega
    step as ⟨u, back, hu, hback⟩
    step as ⟨b, hb⟩
    have eb : b.val = k.val := by rw [hb]; scalar_tac
    step as ⟨b1, h4⟩
    step with node as ⟨t, wt, ht⟩
    step with sub as ⟨t1, w1, e1⟩
    step with mul as ⟨y', wy', hy'⟩
    rw [ek] at hy
    refine ⟨_, rfl, ?_, wy', ?_⟩
    · dsimp only
      rw [hback, alloc.vec.Vec.set_val_eq]
      exact Held.put ⟨h1, h2, h3⟩ lk wy (hy.trans (if_pos (by omega)).symm) fun j _ c => if_congr (by omega) rfl rfl
    · dsimp only
      rw [hy', hy, e1, ht, h4, eb, show n.val - (i.val + 1) = k.val by omega, prod_eq_prod_Ico_succ_bot lk, mul_comm]
  · rintro it it' ⟨o, y⟩ e h
    simp only [nunatak.proof.basis_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, h.1.congr fun j _ => by simp⟩
theorem out_loop (lo : U32) (z : F) (n : Usize) (top : lo.val + n.val ≤ 2 ^ 16) (w : R.wf z) (d o : alloc.vec.Vec F)
    (D A : ℕ → R.E) (hd : Held R d.val n.val D) (ho : Held R o.val n.val A) (a : F) (wa : R.wf a) (ha : R.val a = 1) :
    nunatak.proof.basis_loop2 fi ⟨0#usize, n⟩ lo z d o a (alloc.vec.Vec.with_capacity F n) ⦃ r => Held R r.val n.val fun k =>
      (∏ m ∈ range k, (R.val z - R.nd (lo.val + m))) * A k * D k ⦄ := by
  have mul := L.mul
  have sub := L.sub
  have node := L.node
  have getv := @vec_get F B R
  obtain ⟨d1, d2, d3⟩ := hd
  obtain ⟨o1, o2, o3⟩ := ho
  unfold nunatak.proof.basis_loop2
  refine index_loop _ (fun j (s : F × alloc.vec.Vec F) => Held R s.2.val j
      (fun k => (∏ m ∈ range k, (R.val z - R.nd (lo.val + m))) * A k * D k) ∧
    R.wf s.1 ∧ R.val s.1 = ∏ m ∈ range j, (R.val z - R.nd (lo.val + m))) _ _ _ _ (by simp)
    ⟨.nil _, wa, by simpa using ha⟩ ?_ ?_
  · rintro i it it' ⟨y, x⟩ hi e ⟨h, wy, hy⟩
    simp only [nunatak.proof.basis_loop2.body, e, bind_tc_ok]
    dsimp only at h wy hy
    have := h.1
    step with getv as ⟨t, wt, ht⟩
    step with mul as ⟨t1, w1, e1⟩
    step with getv as ⟨t2, w2, e2⟩
    step with mul as ⟨t3, w3, e3⟩
    step as ⟨x', hx⟩
    · scalar_tac
    step as ⟨b, hb⟩
    have eb : b.val = i.val := by rw [hb]; scalar_tac
    step as ⟨b1, h4⟩
    step with node as ⟨t4, w4, e4⟩
    step with sub as ⟨t5, w5, e5⟩
    step with mul as ⟨y', wy', hy'⟩
    exact ⟨_, rfl, hx ▸ h.concat w3 (by rw [e3, e1, hy, ht, e2, o3 _ hi, d3 _ hi]), wy',
      by rw [hy', hy, e5, e4, h4, eb, prod_range_succ]⟩
  · rintro it it' ⟨o, y⟩ e h
    simp only [nunatak.proof.basis_loop2.body, e, bind_tc_ok]
    exact ⟨_, rfl, h.1⟩
omit L in
theorem prod_nodes {E : Type} [Field E] (g : ℕ → E) {lo hi k : ℕ} (h : lo ≤ hi) :
    ∏ m ∈ (Icc lo hi).erase (lo + k), g m = ∏ m ∈ range (hi - lo + 1), if m = k then 1 else g (lo + m) := by
  have e : ∏ m ∈ (Icc lo hi).erase (lo + k), g m = ∏ m ∈ Icc lo hi, if m = lo + k then 1 else g m := by
    rw [← filter_ne', prod_filter]
    exact prod_congr rfl fun m _ => by split_ifs <;> first | rfl | contradiction
  rw [e, ← Finset.Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range, show hi + 1 - lo = hi - lo + 1 by omega]
  exact prod_congr rfl fun m _ => by simp only [Nat.add_right_inj]
omit L in
theorem prod_split {E : Type} [Field E] (g : ℕ → E) {n k : ℕ} (h : k < n) :
    (∏ m ∈ range n, if m = k then 1 else g m) = (∏ m ∈ range k, g m) * ∏ m ∈ Ico (k + 1) n, g m := by
  rw [← prod_range_mul_prod_Ico _ h.le, prod_eq_prod_Ico_succ_bot h, if_pos rfl, one_mul]
  congr 1
  · exact prod_congr rfl fun m hm => if_neg (mem_range.1 hm).ne
  · exact prod_congr rfl fun m hm => if_neg (by have := (mem_Ico.1 hm).1; omega)
theorem basis_spec (lo hi : U32) (z : F) (h : lo.val ≤ hi.val) (top : hi.val < 2 ^ 16) (w : R.wf z) :
    nunatak.proof.basis fi lo hi z ⦃ r =>
      Held R r.val (hi.val - lo.val + 1) fun k => lag R.nd lo.val hi.val (lo.val + k) (R.val z) ⦄ := by
  have one := L.one
  have zeros := zeros_spec L
  have l0 := den_loop L lo
  have l1 := after_loop L lo z
  have inv := invert_all_spec L
  unfold nunatak.proof.basis
  step as ⟨i, hi0⟩
  step as ⟨i1, hi1⟩
  step as ⟨n, hn⟩
  have en : n.val = hi.val - lo.val + 1 := by rw [hn]; scalar_tac
  have cap : lo.val + n.val ≤ 2 ^ 16 := by omega
  step with l0 as ⟨d, hd⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, Std.uncurry_apply_pair]
  have nz (k : ℕ) (hk : k < n.val) :
      (∏ m ∈ range n.val, if m = k then 1 else R.nd (lo.val + k) - R.nd (lo.val + m)) ≠ 0 :=
    prod_ne_zero_iff.2 fun m hm => by
      have := mem_range.1 hm
      split
      · exact one_ne_zero
      · exact sub_ne_zero.2 fun e => by
          have := L.nodes (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) e
          omega
  have ls : d.slice.val.length = n.val := hd.1
  have rs (k : ℕ) (hk : k < n.val) : rd R d.slice.val k = _ := hd.2.2 k hk
  refine spec_bind (inv d.slice hd.2.1 (fun k hk => by rw [rs k (by omega)]; exact nz k (by omega)) (by omega))
    fun s1 h1 => ?_
  step with zeros as ⟨o, ho⟩
  step with one as ⟨a, wa, ha⟩
  step with l1 as ⟨o1, ho1⟩
  step with one as ⟨a1, wa1, ha1⟩
  have hd2 : Held R (⟨s1⟩ : alloc.vec.Vec F).val n.val fun k =>
      (∏ m ∈ range n.val, if m = k then 1 else R.nd (lo.val + k) - R.nd (lo.val + m))⁻¹ :=
    (ls ▸ h1 : Held R s1.val n.val _).congr fun k hk => by rw [rs k hk]
  refine spec_bind (out_loop L lo z n cap w _ o1 _ _ hd2 ho1 a1 wa1 ha1) fun r hr => spec_bind (wipe_spec L _) fun _ _ => .ret ?_
  rw [← en]
  refine hr.congr fun k hk => ?_
  unfold lag
  rw [prod_div_distrib, prod_nodes _ h, prod_nodes _ h, ← en, prod_split (fun m => R.val z - R.nd (lo.val + m)) hk,
    div_eq_mul_inv]
omit L in
theorem takeAt_range {E : Type} [Field E] (nd : ℕ → E) (lo n : ℕ) (g : ℕ → E) (z : E) :
    takeAt nd lo (lo + n) g z = ∑ k ∈ range (n + 1), lag nd lo (lo + n) (lo + k) z * g (lo + k) := by
  unfold takeAt
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, show lo + n + 1 - lo = n + 1 by omega]
theorem evaluate_spec (lo : U32) (v : Slice F) (z : F) (pos : 0 < v.val.length) (top : lo.val + v.val.length ≤ 2 ^ 16)
    (wv : Wf R v.val) (w : R.wf z) : nunatak.proof.evaluate fi lo v z ⦃ x => R.wf x ∧
      R.val x = takeAt R.nd lo.val (lo.val + v.val.length - 1) (fun y => rd R v.val (y - lo.val)) (R.val z) ⦄ := by
  have basis := basis_spec L
  unfold nunatak.proof.evaluate
  step as ⟨i1, h1⟩
  have e1 : i1.val = v.val.length := by rw [h1]; scalar_tac
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step with basis as ⟨b, hb⟩
  obtain ⟨n, hn⟩ : ∃ n, v.val.length = n + 1 := ⟨v.val.length - 1, by omega⟩
  have e3 : i3.val = lo.val + n := by omega
  rw [e3, Nat.add_sub_cancel_left] at hb
  refine spec_bind (dot_spec L _ v (by simp [hb.1, hn]) (by simpa using hb.2.1) wv) fun x hx =>
    spec_bind (wipe_spec L _) fun _ _ => .ret ⟨hx.1, ?_⟩
  rw [hx.2, hn, show lo.val + (n + 1) - 1 = lo.val + n by omega, takeAt_range]
  exact sum_congr rfl fun k hk => by rw [deref_val, hb.2.2 k (mem_range.1 hk), Nat.add_sub_cancel_left]
theorem last_values_spec (us vs : Slice F) (l : ℕ) (hl : l ≤ 64) (hu : us.val.length = l + 1) (hv : vs.val.length = l + 1)
    (wu : Wf R us.val) (wv : Wf R vs.val) : nunatak.proof.last_values fi us vs ⦃ r => Held R r.val (2 * l + 1) fun j =>
      takeAt R.nd 0 l (rd R us.val) (R.nd j) * takeAt R.nd 0 l (rd R vs.val) (R.nd j) ⦄ := by
  have mul := L.mul
  have node := L.node
  have get := @slice_at F B R
  have basis := basis_spec L
  have inj : Set.InjOn R.nd (Icc 0 l : Finset ℕ) := Nunatak.Engine.Check.injOn_Icc L.nodes (by omega)
  unfold nunatak.proof.last_values nunatak.proof.last_values_loop
  step as ⟨n, hn⟩
  obtain rfl : l = n.val := by scalar_tac
  clear hn
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  rw [show 2 * n.val + 1 = i4.val by omega]
  refine index_loop _ (fun k (o : alloc.vec.Vec F) => Held R o.val k fun j =>
    takeAt R.nd 0 n.val (rd R us.val) (R.nd j) * takeAt R.nd 0 n.val (rd R vs.val) (R.nd j)) _ _ _ _ (by simp) (.nil _) ?_ ?_
  · rintro j it it' o hj e h
    simp only [nunatak.proof.last_values_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have := h.1
    split
    · rename_i c
      have c : j.val ≤ n.val := by scalar_tac
      step with get as ⟨t, wt, ht⟩
      step with get as ⟨t1, w1, e1⟩
      step with mul as ⟨t2, w2, e2⟩
      step as ⟨o', ho⟩
      refine ⟨_, rfl, ho ▸ h.concat w2 ?_⟩
      rw [e2, ht, e1, Nunatak.Engine.Check.takeAt_node _ _ _ _ inj (mem_Icc.2 ⟨Nat.zero_le _, c⟩),
        Nunatak.Engine.Check.takeAt_node _ _ _ _ inj (mem_Icc.2 ⟨Nat.zero_le _, c⟩)]
    · step as ⟨a, ha⟩
      have ea : a.val = n.val := by rw [ha]; scalar_tac
      step as ⟨b, hb⟩
      have eb : b.val = j.val := by rw [hb]; scalar_tac
      step with node as ⟨t, wt, ht⟩
      step with basis as ⟨g, hg⟩
      have dot (x : Slice F) (hx : x.val.length = n.val + 1) (wx : Wf R x.val) : nunatak.proof.dot fi g.deref x ⦃ y =>
          R.wf y ∧ R.val y = takeAt R.nd 0 n.val (rd R x.val) (R.nd j.val) ⦄ := by
        refine spec_mono (dot_spec L _ x (by simp [hg.1, hx, ea]) (by simpa using hg.2.1) wx) fun y hy => ⟨hy.1, ?_⟩
        have := takeAt_range R.nd 0 n.val (rd R x.val) (R.nd j.val)
        rw [Nat.zero_add] at this
        rw [hy.2, hx, this]
        exact sum_congr rfl fun k hk => by
          rw [deref_val, hg.2.2 k (by have := mem_range.1 hk; simp; omega), ht, ea, eb]; simp
      step with dot as ⟨t1, w1, e1⟩
      step with dot as ⟨t2, w2, e2⟩
      step with mul as ⟨t3, w3, e3⟩
      step as ⟨o', ho⟩
      exact ⟨_, rfl, ho ▸ h.concat w3 (by rw [e3, e1, e2])⟩
  · rintro it it' x e h
    simp only [nunatak.proof.last_values_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

end Refine.Nunatak.Check
