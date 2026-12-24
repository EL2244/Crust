import Refine.SeedEngine.Proof.Tree.Base
/-! # Facts on eq and on sums over groups -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset

namespace Groups

theorem eqAt_split (u : List K) (m x y : ℕ) (hx : x < 2 ^ m) : eqAt u (2 ^ m * y + x) = eqAt (u.take m) x * eqAt (u.drop m) y := by
  unfold eqAt
  rcases le_total m u.length with h | h
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
    rw [List.length_take, List.length_drop, hn, prod_range_add, min_eq_left (by omega), Nat.add_sub_cancel_left]
    congr 1
    · refine prod_congr rfl fun i hi => ?_
      have hi := mem_range.1 hi
      rw [Nat.testBit_two_pow_mul_add _ hx, if_pos hi]
      simp [List.getD_eq_getElem?_getD, hi]
    · refine prod_congr rfl fun i _ => ?_
      rw [Nat.testBit_two_pow_mul_add _ hx, if_neg (by omega), Nat.add_sub_cancel_left]
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  · rw [List.take_of_length_le h, List.drop_eq_nil_of_le h]
    simp only [List.length_nil, range_zero, prod_empty, mul_one]
    refine prod_congr rfl fun i hi => ?_
    rw [Nat.testBit_two_pow_mul_add _ hx, if_pos (by have := mem_range.1 hi; omega)]

/-- eq on the low bits, on the next eight and on the rest. -/
theorem eqAt_three (u : List K) (m x run : ℕ) (hx : x < 2 ^ m) : eqAt u (2 ^ m * run + x) =
    eqAt (u.take m) x * (eqAt ((u.drop m).take 8) (run % 256) * eqAt (u.drop (m + 8)) (run / 256)) := by
  have := eqAt_split (u.drop m) 8 (run % 256) (run / 256) (Nat.mod_lt _ (by norm_num))
  rw [show 2 ^ 8 * (run / 256) + run % 256 = run by omega, List.drop_drop] at this
  rw [eqAt_split u m x run hx, this]

theorem three_bounds {L m run count : ℕ} (h0 : 0 < count) (hc : count ≤ 2 ^ m) (hr : 2 ^ m * run + count ≤ 2 ^ L) :
    count ≤ 2 ^ min m L ∧ run % 256 < 2 ^ min 8 (L - m) ∧ run / 256 < 2 ^ (L - (m + 8)) := by
  rcases le_total L m with h | h
  · have : 2 ^ L ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h
    have e : run = 0 := by
      by_contra c
      have : 2 ^ m * 1 ≤ 2 ^ m * run := Nat.mul_le_mul_left _ (by omega)
      omega
    subst e
    exact ⟨by rw [min_eq_right h]; omega, Nat.two_pow_pos _, Nat.two_pow_pos _⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    have hn : run < 2 ^ n := by
      rw [pow_add] at hr
      exact Nat.lt_of_mul_lt_mul_left (a := 2 ^ m) (by omega)
    rw [min_eq_left h, Nat.add_sub_cancel_left, show m + n - (m + 8) = n - 8 by omega]
    refine ⟨hc, ?_⟩
    rcases le_total n 8 with g | g
    · have : 2 ^ n ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) g
      rw [min_eq_right g, Nat.sub_eq_zero_of_le g]
      omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le g
      rw [min_eq_left g, Nat.add_sub_cancel_left]
      rw [pow_add] at hn
      omega

theorem dot_range (n : ℕ) (f g : ℕ → K) : dot ((List.range n).map f) ((List.range n).map g) = ∑ x ∈ range n, f x * g x := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [sum_range_succ, ← ih, List.range_succ, List.map_append, List.map_append, dot, List.zipWith_append (by simp)]
    simp [dot]

/-- The lowest bit of an element, turned over. -/
theorem elK_flip (a b : k.K) (y : U64) (hy : y.val = (a.val[0]!).val ^^^ 1) (hb : b.val = a.val.set 0 y) : elK b = elK a + 1 := by
  obtain ⟨x, l, e⟩ : ∃ x l, a.val = x :: l := List.exists_cons_of_length_pos (by have := a.property; simp_all)
  rw [e] at hy hb
  have hx : x.val < 2 ^ 64 := x.hBounds
  have hy' : y.val < 2 ^ 64 := y.hBounds
  simp only [List.set_cons_zero, List.getElem!_cons_zero] at hy hb
  rw [elK, elK, hb, e, wide_cons, wide_cons, digits_add _ hx, digits_add _ hy', hy, digits_xor, digits_one]
  ring

/-- The first n entries of a list over K. -/
theorem elsK_slice {l s : List k.K} {n : ℕ} {f : ℕ → K} (e : s = List.slice 0 n l) (h : n ≤ l.length) (hf : ∀ i < n, elK l[i]! = f i) :
    elsK s = (List.range n).map f := by
  subst e
  refine elsK_eq (by simp [List.slice, h]) fun i hi => ?_
  rw [← hf i hi]
  simp [List.slice, List.getElem!_eq_getElem?_getD, hi]

theorem eqs_get {l : List k.K} {u : List K} (e : elsK l = eqs u) : l.length = 2 ^ u.length ∧ ∀ i < 2 ^ u.length, elK l[i]! = eqAt u i :=
  elK_of_elsK e

theorem zip_range (n : ℕ) (f g : ℕ → K) :
    List.zipWith (· * ·) ((List.range n).map f) ((List.range n).map g) = (List.range n).map fun x => f x * g x := by
  simp [List.zipWith_map_left, List.zipWith_map_right, List.zipWith_self]

theorem squareOf_ones {f : ℕ → K} {len x : ℕ} (h : ∀ n, len ≤ n → f n = 1) (hx : len ≤ 4 * x) : squareOf f x = 0 := by
  rw [squareOf, h _ hx, h _ (by omega), CharTwo.add_self_eq_zero, zero_mul]
theorem sideOf_ones {f : ℕ → K} {len x : ℕ} (o : Option ℕ) (h : ∀ n, len ≤ n → f n = 1) (hx : len ≤ 4 * x) : sideOf o f x = 0 := by
  cases o with
  | none => rfl
  | some a => rw [sideOf, h _ (by omega), h _ (by omega), mul_one, CharTwo.add_self_eq_zero]

/-- A set of words, each with 16 groups. -/
theorem sum_words (n : ℕ) (g : ℕ → K) : ∑ w ∈ range n, ∑ x ∈ range 16, g (16 * w + x) = ∑ x ∈ range (16 * n), g x := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, mul_add, mul_one, sum_range_add]

theorem get_set {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) (j : ℕ) (x : α) :
    (l.set i x)[j]! = if j = i then x else l[j]! := by
  split
  · subst_vars; simp [List.getElem!_eq_getElem?_getD, h]
  · rename_i c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
theorem get_at {α : Type} [Inhabited α] {l : List α} {i j : ℕ} {x : α} {h : i < l.length} (e : x = l[i]) (e' : i = j) : x = l[j]! := by
  subst e'; rw [e, getElem!_pos l i h]
/-- A slice put back at the start. -/
theorem get_back {l s : List k.K} {n : ℕ} {f : ℕ → K} (h : n ≤ l.length) (e : elsK s = (List.range n).map f) :
    ∀ i < n, elK (l.setSlice! 0 s)[i]! = f i := by
  intro i hi
  obtain ⟨e1, e2⟩ := elK_of_elsK e
  rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), Nat.sub_zero, e2 i hi]

end Groups
end Refine.SeedEngine.Proof
