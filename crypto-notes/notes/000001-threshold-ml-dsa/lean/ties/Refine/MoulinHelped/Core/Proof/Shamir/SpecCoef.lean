import Refine.MoulinHelped.Core.Proof.Shamir.Product
import Refine.MoulinHelped.Core.Proof.Shamir.SpecFit
/-! # The product of the linear factors -/
noncomputable section
namespace Refine.Helped
open Rust hiding span_loop slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core Finset
variable [X : moulin_core.Ext] {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

omit X in
theorem pts_getD_map_set {α : Type} (l : List α) (f : α → ZMod m) (c j : ℕ) (x : α) (hc : c < l.length) :
    ((l.set c x).map f).getD j 0 = if c = j then f x else (l.map f).getD j 0 := by
  rw [List.map_set]; simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs <;> simp_all

omit X in
theorem pts_ext_getD (l1 l2 : List (ZMod m)) (h : l1.length = l2.length) (hj : ∀ j < l1.length, l1.getD j 0 = l2.getD j 0) :
    l1 = l2 :=
  List.ext_getElem h fun j h1 h2 => by
    have := hj j h1
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

omit X in
theorem pts_product_inner (L : Laws I m) (ps : Slice F) (k : Usize) (hk : k.val < ps.val.length) (hpg : Goods L ps.val)
    (o : List (ZMod m)) (all : alloc.vec.Vec F) (c : Usize) (hag : Goods L all.val) (hal : all.val.length = o.length + 1)
    (hc : c.val + 1 = o.length)
    (hA : ∀ j < all.val.length, (all.val.map L.val).getD j 0 =
      if c.val < j then (stepL o ((ps.val.map L.val).getD k.val 0)).getD j 0 else o.getD j 0) :
    shamir.product_loop0_loop0 I ps all k c ⦃ r => Goods L r.val ∧ r.val.length = o.length + 1 ∧
      ∀ j < r.val.length, (r.val.map L.val).getD j 0 =
        if 0 < j then (stepL o ((ps.val.map L.val).getD k.val 0)).getD j 0 else o.getD j 0 ⦄ := by
  unfold shamir.product_loop0_loop0
  set n := stepL o ((ps.val.map L.val).getD k.val 0) with hn
  refine loop.spec_decr_nat (fun x => x.2.val) (fun x => Goods L x.1.val ∧ x.1.val.length = o.length + 1 ∧
    x.2.val + 1 ≤ o.length ∧ ∀ j < x.1.val.length, (x.1.val.map L.val).getD j 0 =
      if x.2.val < j then n.getD j 0 else o.getD j 0) _ _ _ ?_ ⟨hag, hal, by show c.val + 1 ≤ o.length; omega, hA⟩
  rintro ⟨A, c⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  simp only [shamir.product_loop0_loop0.body]
  split
  · rename_i hc0
    have hc0' : 0 < c.val := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨t, ht⟩
    step as ⟨t1, ht1⟩
    step as ⟨t2, ht2⟩
    have gt : L.good t := h1 t (by rw [ht]; exact List.getElem_mem _)
    have gt1 : L.good t1 := hpg t1 (by rw [ht1]; exact List.getElem_mem _)
    have gt2 : L.good t2 := h1 t2 (by rw [ht2]; exact List.getElem_mem _)
    refine spec_bind (L.mul t1 t2 gt1 gt2) ?_
    rintro t3 ⟨g3, v3⟩
    refine spec_bind (L.sub t t3 gt g3) ?_
    rintro t4 ⟨g4, v4⟩
    step as ⟨u, back, hu, hback⟩
    step as ⟨c1, hc1⟩
    subst hback
    have hsv : (A.set c t4).val = A.val.set c.val t4 := by simp [alloc.vec.Vec.set_val_eq]
    have hcA : c.val < A.val.length := by omega
    have hvt : L.val t = o.getD (c.val - 1) 0 := by
      have := h4 (c.val - 1) (by omega)
      rw [if_neg (by omega)] at this
      have hiv : i.val = c.val - 1 := hi
      rw [← this, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega), ht]
      simp [hiv]
    have hvt2 : L.val t2 = o.getD c.val 0 := by
      have := h4 c.val hcA
      rw [if_neg (by omega)] at this
      rw [← this, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hcA, ht2]; rfl
    have hvt1 : L.val t1 = (ps.val.map L.val).getD k.val 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk, ht1]; rfl
    refine ⟨?_, by simp [hsv, h2], by omega, ?_, by omega⟩
    · intro y hy
      rw [hsv] at hy
      rcases List.mem_or_eq_of_mem_set hy with hy | hy
      · exact h1 y hy
      · exact hy ▸ g4
    · intro j hj
      rw [hsv] at hj ⊢
      rw [List.length_set] at hj
      rw [pts_getD_map_set _ _ _ _ _ hcA]
      by_cases hjc : c.val = j
      · rw [if_pos hjc, ← hjc, if_pos (show c1.val < c.val by omega), hn, stepL_getD, if_neg (by omega), v4, v3, hvt,
          hvt1, hvt2]
      · rw [if_neg hjc, h4 j hj]
        by_cases hcj : c.val < j
        · rw [if_pos hcj, if_pos (by omega)]
        · rw [if_neg hcj, if_neg (by omega)]
  · rename_i hc0
    have hc0' : c.val = 0 := by scalar_tac
    refine (spec_ok _).2 ⟨h1, h2, fun j hj => by rw [h4 j hj, hc0']⟩

omit X in
theorem pts_product_spec (L : Laws I m) (ps : Slice F) (hpg : Goods L ps.val) (hl : ps.val.length + 1 ≤ Usize.max) :
    shamir.product I ps ⦃ r => Goods L r.val ∧ r.val.map L.val = productL (ps.val.map L.val) ⦄ := by
  unfold shamir.product
  step as ⟨i1, hi1⟩
  refine spec_bind L.one ?_
  rintro one ⟨g1, v1⟩
  have hwc : (alloc.vec.Vec.with_capacity F i1).val = [] := rfl
  step as ⟨A0, hA0⟩
  rw [hwc] at hA0
  unfold shamir.product_loop0
  let J : ℕ → alloc.vec.Vec F → Prop := fun k A => Goods L A.val ∧ A.val.length = k + 1 ∧
    A.val.map L.val = ((ps.val.map L.val).take k).foldl stepL [1]
  refine spec_mono (PointsFit.range_loop _ ps.val.length J (J ps.val.length) ⟨0#usize, ps.len⟩ A0 (by simp) (by simp)
    ⟨by intro y hy; rw [hA0] at hy; simp at hy; exact hy ▸ g1, by simp [hA0], by simp [hA0, v1]⟩ ?_ ?_) ?_
  · rintro k it it' A hk e ⟨j1, j2, j3⟩
    simp only [shamir.product_loop0.body, PointsFit.next] at e ⊢
    simp only [e, bind_tc_ok]
    have hkl : k.val < ps.val.length := hk
    have hAl : A.val.length = k.val + 1 := j2
    step as ⟨i, hi⟩
    step as ⟨t, ht⟩
    have gt : L.good t := j1 t (by rw [ht]; exact List.getElem_mem _)
    step as ⟨all1, hall1⟩
    step as ⟨c, hc⟩
    have hiv : i.val = k.val := by simp at hi; omega
    have hcv : c.val = k.val := by simp at hc; omega
    have hvt : L.val t = (A.val.map L.val).getD k.val 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega), ht]; simp [hiv]
    refine spec_bind (pts_product_inner L ps k hkl hpg (A.val.map L.val) all1 c ?_ ?_ ?_ ?_) ?_
    · intro y hy; rw [hall1] at hy; simp at hy; rcases hy with hy | hy
      · exact j1 y hy
      · exact hy ▸ gt
    · simp [hall1]
    · simp [hcv, hAl]
    · intro j hj
      rw [hall1] at hj ⊢
      simp only [List.length_append, List.length_singleton] at hj
      rw [List.map_append, List.getD_eq_getElem?_getD]
      by_cases hjA : j < A.val.length
      · rw [List.getElem?_append_left (by simpa using hjA), if_neg (by omega), List.getD_eq_getElem?_getD]
      · have hj' : j = k.val + 1 := by omega
        rw [List.getElem?_append_right (by simp; omega), if_pos (by omega), stepL_getD, if_neg (by omega)]
        simp [hj', hAl, hvt]
    rintro r ⟨r1, r2, r3⟩
    step as ⟨t1, ht1⟩
    step as ⟨t2, ht2⟩
    have g1' : L.good t1 := hpg t1 (by rw [ht1]; exact List.getElem_mem _)
    have g2' : L.good t2 := r1 t2 (by rw [ht2]; exact List.getElem_mem _)
    refine spec_bind (L.mul t1 t2 g1' g2') ?_
    rintro t3 ⟨g3, v3⟩
    refine spec_bind L.zero ?_
    rintro t4 ⟨g4, v4⟩
    refine spec_bind (L.sub t4 t3 g4 g3) ?_
    rintro t5 ⟨g5, v5⟩
    step as ⟨u, back, hu, hback⟩
    subst hback
    have hsv : (r.set 0#usize t5).val = r.val.set 0 t5 := by simp [alloc.vec.Vec.set_val_eq]
    have hrl : r.val.length = k.val + 2 := by rw [r2]; simp [hAl]
    have hb : ((ps.val.map L.val).take (k.val + 1)) = (ps.val.map L.val).take k.val ++ [L.val t1] := by
      rw [List.take_add_one, List.getElem?_map, List.getElem?_eq_getElem hkl, ht1]; rfl
    have hvt1 : L.val t1 = (ps.val.map L.val).getD k.val 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hkl, ht1]; rfl
    have hvt2 : L.val t2 = (A.val.map L.val).getD 0 0 := by
      have := r3 0 (by omega)
      rw [if_neg (by omega)] at this
      rw [← this, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega), ht2]; rfl
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · intro y hy
      rw [hsv] at hy
      rcases List.mem_or_eq_of_mem_set hy with hy | hy
      · exact r1 y hy
      · exact hy ▸ g5
    · simp [hsv, hrl]
    · rw [hb, List.foldl_append, ← j3, hsv]
      simp only [List.foldl_cons, List.foldl_nil]
      refine pts_ext_getD _ _ (by simp [stepL_length, hrl, hAl]) fun j hj => ?_
      rw [pts_getD_map_set _ _ _ _ _ (by omega)]
      by_cases hj0 : 0 = j
      · subst hj0
        rw [if_pos rfl, stepL_getD, if_pos rfl, v5, v4, v3, hvt1, hvt2]
      · rw [if_neg hj0, r3 j (by simp at hj; omega), if_pos (by omega), hvt1]
  · rintro it A e hJ
    simp only [shamir.product_loop0.body, PointsFit.next] at e ⊢
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hJ⟩
  · rintro A ⟨j1, j2, j3⟩
    refine ⟨j1, ?_⟩
    rw [j3, List.take_of_length_le (by simp), productL]

end Refine.Helped
