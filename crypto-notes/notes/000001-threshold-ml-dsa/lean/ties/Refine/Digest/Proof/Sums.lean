import Refine.Digest.Proof.Ring
import Digest.Proof.Round

/-! # Exact sums -/

namespace Refine.Digest

open Aeneas Aeneas.Std Aeneas.Std.WP Finset aggregate_digest _root_.Digest Rust Result ControlFlow

theorem get_set {T : Type} [Inhabited T] {N : Usize} (a : Array T N) (i : Usize) (v : T) (hi : i.val < N.val)
    (j : ℕ) : (a.set i v).val[j]! = if j = i.val then v else a.val[j]! := by
  have hl : i.val < a.val.length := by have := a.property; omega
  split_ifs with c
  · subst c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]

theorem at_eq {T : Type} [Inhabited T] {l : List T} {i j : ℕ} {h : i < l.length} (e : i = j) : l[i] = l[j]! := by
  subst e; exact (getElem!_pos l i h).symm

@[step] theorem place_spec (e : Usize) (he : e.val < 107) : digest.place e ⦃ r =>
    r.1.val = (place e.val).1.number ∧ r.2.val = (place e.val).2.val ⦄ := by
  unfold digest.place place
  split
  · step*
    have : e.val < 96 := by scalar_tac
    simp only [this, if_true, Row.number, Sum.elim_inl, Fin.val_ofNat]
    omega
  · step*
    have : ¬ e.val < 96 := by scalar_tac
    simp only [this, if_false, Row.number, Sum.elim_inr, Fin.val_ofNat]
    omega

theorem place_used : ∀ e < 107, Used (place e).1 (place e).2 ∧ entry (place e).1 (place e).2 = e := by
  decide

/-- Digit i as a polynomial modulo P. -/
def digitPoly (x : RustDigits) (i : ℕ) : RP := .of fun u => (x.val[i]!.val[u.val]!.val : ℕ)

theorem red_digits (x : RustDigits) (c : Fin 2) (g : Fin 6) :
    red (digits x) c g = if 6 * c.val + g.val < 11 then digitPoly x (6 * c.val + g.val) else 0 := by
  ext u
  simp only [red, digits, digitPoly, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

@[step] theorem widen_spec (x : RustDigits) (y : Array Words256 11#usize) (i : Usize) (hi : i.val < 11) :
    digest.transform_digits_loop0_loop0 ⟨0#usize, 256#usize⟩ x y i ⦃ r =>
      (∀ u < 256, r.val[i.val]!.val[u]!.val = x.val[i.val]!.val[u]!.val) ∧
        ∀ j ≠ i.val, r.val[j]! = y.val[j]! ⦄ := by
  refine index_loop _ (fun k r => (∀ u < k, r.val[i.val]!.val[u]!.val = x.val[i.val]!.val[u]!.val) ∧
    ∀ j ≠ i.val, r.val[j]! = y.val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro u it it' r hu e ⟨h1, h2⟩
    unfold digest.transform_digits_loop0_loop0.body
    simp only [e, bind_tc_ok]
    step*
    subst_vars
    refine ⟨_, rfl, fun v hv => ?_, fun j hj => ?_⟩
    · rw [get_set _ _ _ hi, if_pos rfl, get_set _ _ _ hu]
      split_ifs with c
      · subst c; simp_lists; scalar_tac
      · rw [← h1 v (by omega)]; simp_lists
    · rw [get_set _ _ _ hi, if_neg hj, h2 j hj]
  · rintro it it' r e h
    unfold digest.transform_digits_loop0_loop0.body
    simp only [e, bind_tc_ok]
    step*
    exact ⟨_, rfl, h⟩

@[step] theorem transform_digits_spec (x : RustDigits) :
    digest.transform_digits x ⦃ r => ∀ i < 11, IsTransform r.val[i]! (digitPoly x i) ⦄ := by
  unfold digest.transform_digits
  refine index_loop _ (fun k r => ∀ i < k, IsTransform r.val[i]! (digitPoly x i)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e h
    unfold digest.transform_digits_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨y, hy, hy'⟩
    step as ⟨a, back, ha, hb⟩
    have ea : a = y.val[i.val]! := by rw [ha]; simp_lists
    have red : Reduced a := (reduced_iff a).2 fun u hu => by
      rw [ea, hy u hu, P_val]; scalar_tac
    have val : poly a = digitPoly x i.val := by
      ext u; simp only [poly, digitPoly, Poly.of_apply, ea, hy _ u.isLt]
    step as ⟨a1, h1⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    rw [hb, get_set _ _ _ hi]
    split_ifs with c
    · rw [c, ← val]; exact h1
    · rw [hy' j c]; exact h j (by omega)
  · rintro it it' r e h
    unfold digest.transform_digits_loop0.body
    simp only [e, bind_tc_ok]
    step*

@[step] theorem transform_matrix_spec (m : matrix.KeyMatrix) (G : KeyMatrix) (h : HoldsMatrix m G) :
    digest.transform_matrix m ⦃ r => ∀ t c, IsTransform r.val[2 * t.number + c.val]! (G t c) ⦄ := by
  have all : ∀ i < 36, Reduced m.entries.val[i]! := fun i hi => by
    have := (h (if c : i / 2 < 16 then .inl ⟨_, c⟩ else .inr ⟨i / 2 - 16, by omega⟩) ⟨i % 2, by omega⟩).1
    convert this using 2
    split_ifs <;> simp only [Row.number, Sum.elim_inl, Sum.elim_inr] <;> omega
  refine spec_mono (fill_loop _ (fun i v => IsTransform v (poly m.entries.val[i]!)) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' y _ hi e _ h2
    unfold digest.transform_matrix_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨a, back, ha, hb⟩
    have ea : a = m.entries.val[i.val]! := by rw [← h2 _ (.inr le_rfl), ha]; simp_lists
    have red : Reduced a := ea ▸ all _ hi
    step as ⟨a1, h1⟩
    exact ⟨a1, ea ▸ h1, by rw [hb]⟩
  · intro it it' y e
    unfold digest.transform_matrix_loop.body
    simp only [e, bind_tc_ok]
    step*
  · intro r ⟨h1, _⟩ t c
    have := number_lt t
    rw [← (h t c).2]
    exact h1 _ (by simp) (by have := c.isLt; simp; omega)

@[step] theorem zero_spec : digest.Sum.zero ⦃ s => HoldsSum s 0 ⦄ := by
  unfold digest.Sum.zero
  step*
  intro t g h
  have := (entry_spec t g h).1
  rw [Array.repeat_val, getElem!_pos _ _ (by rw [List.length_replicate]; exact this), List.getElem_replicate]
  exact isTransform_zero

/-- One entry of G X, as the code forms it. -/
theorem product_entry (G : KeyMatrix) (x : RustDigits) (t : Row) (g : Fin 6) :
    (G * red (digits x)) t g = G t 0 * digitPoly x g +
      if g.val < 5 then G t 1 * digitPoly x (6 + g.val) else 0 := by
  have := g.isLt
  rw [Matrix.mul_apply, Fin.sum_univ_two, red_digits, red_digits, if_pos (by simp; omega)]
  by_cases c : g.val < 5
  · rw [if_pos c, if_pos (by simp; omega)]; simp
  · rw [if_neg c, if_neg (by simp; omega)]; simp

@[step] theorem add_sum_spec (s : digest.Sum) (V : Value) (m : matrix.KeyMatrix) (G : KeyMatrix) (x : RustDigits)
    (hs : HoldsSum s V) (hm : HoldsMatrix m G) :
    digest.Sum.add s m x ⦃ s' => HoldsSum s' (V + G * red (digits x)) ⦄ := by
  unfold digest.Sum.add
  step as ⟨m1, hm1⟩
  step as ⟨x1, hx1⟩
  have hE : digest.ENTRIES.val = 107 := by simp [digest.ENTRIES]
  refine index_loop _ (fun k r => ∀ t g, Used t g → IsTransform r.transforms.val[entry t g]!
    (if entry t g < k then (V + G * red (digits x)) t g else V t g)) _ _ _ _ (by simp)
    (fun t g u => by simpa using hs t g u) ?_ ?_
  · rintro e it it' r he en h
    rw [hE] at he
    obtain ⟨used, back⟩ := place_used _ he
    have now := h _ _ used
    rw [back, if_neg (lt_irrefl _)] at now
    have ht := number_lt (place e.val).1
    have hg := (place e.val).2.isLt
    -- Writing the finished entry at place e keeps the invariant.
    have close : ∀ (v : Words256) (y : Array Words256 107#usize),
        IsTransform v ((V + G * red (digits x)) (place e.val).1 (place e.val).2) →
        (∀ j, y.val[j]! = if j = e.val then v else r.transforms.val[j]!) → ∀ t g, Used t g →
        IsTransform y.val[entry t g]! (if entry t g < e.val + 1 then (V + G * red (digits x)) t g else V t g) := by
      intro v y hv hy t g u
      rw [hy]
      by_cases c : entry t g = e.val
      · rw [if_pos c, if_pos (by omega)]
        rwa [← c, (entry_spec t g u).2] at hv
      · rw [if_neg c]
        have := h t g u
        simpa only [show entry t g < e.val + 1 ↔ entry t g < e.val by omega] using this
    unfold digest.Sum.add_loop.body
    simp only [en, bind_tc_ok]
    step as ⟨t, g, et, eg⟩
    step as ⟨a, bk, ha, hb⟩
    step as ⟨i, hi⟩
    step as ⟨a1, h1⟩
    step as ⟨a2, h2⟩
    have ta : IsTransform a (V (place e.val).1 (place e.val).2) := by convert now; rw [ha]; simp_lists
    have t1 : IsTransform a1 (G (place e.val).1 0) := by
      convert hm1 (place e.val).1 0 using 1; rw [h1]; simp_lists; simp [hi, et]
    have t2 : IsTransform a2 (digitPoly x (place e.val).2) := by
      convert hx1 (place e.val).2 (by omega) using 1; rw [h2]; simp_lists; simp [eg]
    step with add_product_spec _ _ _ _ _ _ ta t1 t2 as ⟨a3, h3⟩
    split
    · rename_i c
      have c' : (place e.val).2.val < 5 := by scalar_tac
      step as ⟨a5, bk1, ha5, hb1⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨a6, h6⟩
      step as ⟨i3, hi3⟩
      step as ⟨a7, h7⟩
      have t5 : a5 = a3 := by rw [ha5]; subst hb; simp_lists
      have t6 : IsTransform a6 (G (place e.val).1 1) := by
        rw [h6, at_eq (j := 2 * (place e.val).1.number + (1 : Fin 2).val) (by rw [hi2, hi1, et]; rfl)]; exact hm1 _ 1
      have t7 : IsTransform a7 (digitPoly x (6 + (place e.val).2)) := by
        rw [h7, at_eq (j := 6 + (place e.val).2.val) (by rw [hi3, eg])]; exact hx1 _ (by omega)
      step with add_product_spec _ _ _ _ _ _ (t5 ▸ h3) t6 t7 as ⟨a8, h8⟩
      refine ⟨_, rfl, close a8 _ ?_ fun j => ?_⟩
      · rwa [Matrix.add_apply, product_entry, if_pos c', ← add_assoc]
      · rw [hb1, hb, get_set _ _ _ he, get_set _ _ _ he]; split_ifs <;> rfl
    · rename_i c
      have c' : ¬ (place e.val).2.val < 5 := by scalar_tac
      step*
      refine ⟨_, rfl, close a3 _ ?_ fun j => ?_⟩
      · rwa [Matrix.add_apply, product_entry, if_neg c', add_zero]
      · rw [hb, get_set _ _ _ he]
  · rintro it it' r e h
    unfold digest.Sum.add_loop.body
    simp only [e, bind_tc_ok]
    step*
    refine ⟨_, rfl, fun t g u => ?_⟩
    have := h t g u
    rwa [if_pos (by rw [hE]; exact (entry_spec t g u).1)] at this

@[step] theorem entry_spec' (s : digest.Sum) (V : Value) (hs : HoldsSum s V) (e : Usize) (he : e.val < 107) :
    digest.Sum.entry s e ⦃ f => Reduced f ∧ poly f = V (place e.val).1 (place e.val).2 ⦄ := by
  unfold digest.Sum.entry
  obtain ⟨used, back⟩ := place_used _ he
  have now := hs _ _ used
  step as ⟨f, hf⟩
  exact intt_spec _ _ (by convert now; rw [hf, back]; simp_lists)

end Refine.Digest
