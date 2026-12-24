import Refine.SeedEngine.Proof.K.Basic
/-! # The weights of the nodes in K -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset

/-- The numerator and the denominator of the weight of node i, over the nodes under n. -/
private def above (n i : ℕ) (z : K) : K := ∏ m ∈ (range n).erase i, (z - nodeK m)
private def under (n i : ℕ) : K := above n i (nodeK i)
/-- The product of the first j denominators. -/
private def before (n j : ℕ) : K := ∏ l ∈ range j, under n l
private theorem inverse_prod {R : Type} [CommRing R] (s : Finset ℕ) (f : ℕ → R) :
    Ring.inverse (∏ i ∈ s, f i) = ∏ i ∈ s, Ring.inverse (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [prod_insert h, prod_insert h, Ring.mul_inverse_rev, ih, mul_comm]
private theorem lag_eq (n i : ℕ) (z : K) : lag nodeK n i z = above n i z * Ring.inverse (under n i) := by
  rw [lag, under, above, above, inverse_prod, prod_mul_distrib]
private theorem above_succ (n i : ℕ) (z : K) : above (n + 1) i z = if n = i then above n i z else above n i z * (z - nodeK n) := by
  unfold above
  rw [range_add_one]
  split
  · subst_vars; rw [erase_insert (by simp), erase_eq_of_notMem (by simp)]
  · rw [erase_insert_of_ne ‹_›, prod_insert (by simp), mul_comm]
private theorem under_unit {n i : ℕ} (hn : n ≤ 15) (hi : i < n) : IsUnit (under n i) := by
  rw [under, above, IsUnit.prod_iff]
  intro m hm
  rw [mem_erase, mem_range] at hm
  exact nodes_K i (by omega) m (by omega) hm.1.symm
private theorem before_unit {n j : ℕ} (hn : n ≤ 15) (hj : j ≤ n) : IsUnit (before n j) := by
  rw [before, IsUnit.prod_iff]
  exact fun m hm => under_unit hn (by have := mem_range.1 hm; omega)
private theorem before_succ (n j : ℕ) : before n (j + 1) = before n j * under n j := prod_range_succ ..
private theorem nodeK_xor (a b : ℕ) : nodeK (a ^^^ b) = nodeK a - nodeK b := by
  rw [CharTwo.sub_eq_add]; exact digits_xor ..
/-- Place j of a vector, as an element. -/
private def item (v : alloc.vec.Vec k.K) (j : ℕ) : K := elK v.val[j]!
private theorem item_get {v : alloc.vec.Vec k.K} {j : ℕ} (h : j < v.val.length) : elK v.val[j] = item v j := by
  rw [item, getElem!_pos v.val j h]
private theorem item_set (v : alloc.vec.Vec k.K) (i : Usize) (x : k.K) (h : i.val < v.val.length) (j : ℕ) :
    item (v.set i x) j = if j = i.val then elK x else item v j := by
  unfold item
  split
  · subst_vars; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]
  · rename_i c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]

private theorem basis_inner (n i : Usize) (a : k.K) (out below : alloc.vec.Vec k.K) (ho : i.val < out.val.length)
    (hb : i.val < below.val.length) :
    k.K.basis_loop0_loop0 ⟨0#usize, n⟩ a out below i ⦃ o b => o.val.length = out.val.length ∧ b.val.length = below.val.length ∧
      ∀ j, item o j = item out j * (if j = i.val then above n.val j (elK a) else 1) ∧
        item b j = item below j * if j = i.val then under n.val j else 1 ⦄ := by
  unfold k.K.basis_loop0_loop0
  refine index_loop _ (fun t (r : alloc.vec.Vec k.K × alloc.vec.Vec k.K) => r.1.val.length = out.val.length ∧
    r.2.val.length = below.val.length ∧ ∀ j, item r.1 j = item out j * (if j = i.val then above t j (elK a) else 1) ∧
      item r.2 j = item below j * if j = i.val then above t j (nodeK j) else 1) _ _ _ _ (by simp)
    ⟨rfl, rfl, by simp [above]⟩ ?_ ?_
  · rintro m it it' ⟨o, b⟩ hm e ⟨l1, l2, h⟩
    dsimp only at l1 l2 h
    simp only [k.K.basis_loop0_loop0.body, e, bind_tc_ok]
    step*
    · have c : m.val ≠ i.val := by scalar_tac
      refine ⟨_, rfl, by simp [index_mut_back_post, l1], by simp [index_mut_back1_post, l2], fun j => ?_⟩
      have hj := h j
      simp only [index_mut_back_post, index_mut_back1_post]
      rw [item_set _ _ _ (by omega), item_set _ _ _ (by omega)]
      split
      · subst j
        simp only [if_true] at hj
        rw [k4_post, k3_post, k2_post, k1_post, k7_post, k6_post, k5_post, i1_post, UScalar.val_xor, nodeK_xor, item_get, item_get,
          hj.1, hj.2, above_succ, above_succ, if_neg c, if_neg c, CharTwo.sub_eq_add (elK a), mul_assoc, mul_assoc]
        exact ⟨rfl, rfl⟩
      · rename_i c'; simpa [c'] using hj
    · have c : m.val = i.val := by scalar_tac
      refine ⟨_, rfl, l1, l2, fun j => ?_⟩
      have hj := h j
      split
      · subst j; simpa [above_succ, c] using hj
      · rename_i c'; simpa [c'] using hj
  · rintro it it' ⟨o, b⟩ e h
    simp only [k.K.basis_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

private theorem basis_first (n : Usize) (a : k.K) (out below bef : alloc.vec.Vec k.K)
    (ho : out.val = List.replicate n.val k.K.ONE) (hb : below.val = List.replicate n.val k.K.ONE)
    (hf : bef.val = List.replicate (n.val + 1) k.K.ONE) :
    k.K.basis_loop0 ⟨0#usize, n⟩ n a out below bef ⦃ o b f => o.val.length = n.val ∧ b.val.length = n.val ∧ f.val.length = n.val + 1 ∧
      (∀ j < n.val, item o j = above n.val j (elK a) ∧ item b j = under n.val j) ∧ ∀ j ≤ n.val, item f j = before n.val j ⦄ := by
  unfold k.K.basis_loop0
  refine index_loop _ (fun t (r : alloc.vec.Vec k.K × alloc.vec.Vec k.K × alloc.vec.Vec k.K) => r.1.val.length = n.val ∧
    r.2.1.val.length = n.val ∧ r.2.2.val.length = n.val + 1 ∧
    (∀ j < n.val, item r.1 j = (if j < t then above n.val j (elK a) else 1) ∧ item r.2.1 j = if j < t then under n.val j else 1) ∧
    ∀ j ≤ t, item r.2.2 j = before n.val j) _ _ _ _ (by simp)
    ⟨by simp [ho], by simp [hb], by simp [hf], fun j hj => by simp [item, ho, hb, hj], fun j hj => ?_⟩ ?_ ?_
  · obtain rfl : j = 0 := by simpa using hj
    simp [item, hf, before]
  · rintro i it it' ⟨o, b, f⟩ hi e ⟨l1, l2, l3, h1, h2⟩
    dsimp only at l1 l2 l3 h1 h2
    simp only [k.K.basis_loop0.body, e, bind_tc_ok]
    step with basis_inner n i a o b (by omega) (by omega) as ⟨o', b', m1, m2, g⟩
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨p, hp⟩
    step as ⟨i', hi'⟩
    step as ⟨_, back, _, hback⟩
    have new (j) (hj : j < n.val) : item o' j = (if j < i.val + 1 then above n.val j (elK a) else 1) ∧
        item b' j = if j < i.val + 1 then under n.val j else 1 := by
      rw [(g j).1, (g j).2, (h1 j hj).1, (h1 j hj).2]
      rcases lt_trichotomy j i.val with c | c | c
      · simp [c, c.ne, Nat.lt_succ_of_lt c]
      · simp [c]
      · simp [c.ne', c.not_gt, show ¬ j < i.val + 1 by omega]
    refine ⟨_, rfl, m1.trans l1, m2.trans l2, by simp [hback, l3], new, fun j hj => ?_⟩
    simp only [hback]
    rw [item_set _ _ _ (by omega)]
    split
    · subst j; rw [hp, hx, hy, item_get, item_get, h2 _ le_rfl, (new _ hi).2, if_pos (by omega), hi', before_succ]
    · exact h2 j (by omega)
  · rintro it it' ⟨o, b, f⟩ e ⟨l1, l2, l3, h1, h2⟩
    simp only [k.K.basis_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, l1, l2, l3, fun j hj => by simpa [hj] using h1 j hj, h2⟩

private theorem basis_second (n : Usize) (z : K) (out below bef : alloc.vec.Vec k.K) (rest : k.K) (h : n.val ≤ 15)
    (lo : out.val.length = n.val) (lb : below.val.length = n.val) (lf : bef.val.length = n.val + 1)
    (h1 : ∀ j < n.val, item out j = above n.val j z ∧ item below j = under n.val j) (h2 : ∀ j ≤ n.val, item bef j = before n.val j)
    (hr : elK rest = Ring.inverse (before n.val n.val)) :
    k.K.basis_loop1 ⟨0#usize, n⟩ n out below bef rest ⦃ r => r.val.length = n.val ∧ ∀ j < n.val, item r j = lag nodeK n.val j z ⦄ := by
  unfold k.K.basis_loop1
  refine index_loop _ (fun t (r : alloc.vec.Vec k.K × k.K) => r.1.val.length = n.val ∧
    (∀ j < n.val, item r.1 j = if n.val - t ≤ j then lag nodeK n.val j z else above n.val j z) ∧
    elK r.2 = Ring.inverse (before n.val (n.val - t))) _ _ _ _ (by simp)
    ⟨lo, fun j hj => by rw [if_neg (by simp; omega)]; exact (h1 j hj).1, by simpa using hr⟩ ?_ ?_
  · rintro t it it' ⟨o, r⟩ ht e ⟨l1, g1, g2⟩
    dsimp only at l1 g1 g2
    simp only [k.K.basis_loop1.body, e, bind_tc_ok]
    step*
    have hi : i1.val < n.val := by omega
    rw [show n.val - t.val = i1.val + 1 by omega] at g1 g2
    rw [before_succ, Ring.mul_inverse_rev] at g2
    rw [show n.val - (t.val + 1) = i1.val by omega]
    refine ⟨_, rfl, by simp [index_mut_back_post, l1], fun j hj => ?_, ?_⟩
    · simp only [index_mut_back_post]
      rw [item_set _ _ _ (by omega)]
      split
      · subst j
        rw [k4_post, k3_post, k1_post, k2_post, item_get, item_get, g1 _ hi, if_neg (by omega), if_pos le_rfl, g2, h2 _ hi.le, lag_eq,
          mul_assoc, Ring.inverse_mul_cancel _ (before_unit h hi.le), mul_one]
      · rw [g1 j hj]; exact if_congr (by omega) rfl rfl
    · show elK rest1 = _
      rw [rest1_post, k5_post, item_get, (h1 _ hi).2, g2, mul_right_comm, Ring.inverse_mul_cancel _ (under_unit h hi), one_mul]
  · rintro it it' ⟨o, r⟩ e ⟨l1, g1, -⟩
    simp only [k.K.basis_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, l1, fun j hj => by simpa using g1 j hj⟩

@[step] theorem basisK_spec (n : Usize) (a : k.K) (h : n.val ≤ 15) :
    k.K.basis n a ⦃ r => elsK r.val = (List.range n.val).map fun j => lag nodeK n.val j (elK a) ⦄ := by
  unfold k.K.basis
  step with alloc.vec.from_elem_spec k.K.Insts.CoreCloneClone k.K.ONE n rfl as ⟨out, ho, _⟩
  step with alloc.vec.from_elem_spec k.K.Insts.CoreCloneClone k.K.ONE n rfl as ⟨below, hb, _⟩
  step as ⟨i, hi⟩
  step with alloc.vec.from_elem_spec k.K.Insts.CoreCloneClone k.K.ONE i rfl as ⟨bef, hf, _⟩
  step with basis_first n a out below bef ho hb (hi ▸ hf) as ⟨o, b, f, l1, l2, l3, h1, h2⟩
  step as ⟨p, hp⟩
  step as ⟨rest, hr⟩
  refine spec_mono (basis_second n (elK a) o b f rest h l1 l2 l3 h1 h2 ?_) fun r hr => ?_
  · rw [hr, ← h2 _ le_rfl, hp, item_get]
  · refine List.ext_getElem (by simp [elsK, hr.1]) fun j j1 j2 => ?_
    have hj : j < n.val := by simpa using j2
    have := hr.2 j hj
    rw [← item_get (by omega)] at this
    simpa [elsK] using this

end Refine.SeedEngine.Proof
