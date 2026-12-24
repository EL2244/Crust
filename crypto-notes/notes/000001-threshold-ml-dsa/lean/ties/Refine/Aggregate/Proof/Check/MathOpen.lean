import Refine.Aggregate.Proof.Abs
import Refine.Aggregate.Proof.Check.MathList
import Refine.Aggregate.Proof.Messages.MathWords
open Aggregate.Reader Refine.Aggregate.Codes

open Finset Aggregate.Iop Aggregate.Iop.Entries Aggregate.Iop.KeyLists Aggregate.Iop.CompileOuter Aeneas Aeneas.Std

namespace Refine.Aggregate.Math.Check

theorem length_wordsOf (b : Bytes) : (wordsOf b).length = (b.length + 7) / 8 := by
  simp [wordsOf, chunks8_length, nw]

theorem testBit_wordsOf (b : Bytes) (i j : ℕ) : ((wordsOf b).getD i 0).val.testBit j =
    (decide (j < 64) && (b.getD (8 * i + j / 8) 0).val.testBit (j % 8)) := by
  rw [← bodyW_bit, bodyW, wordsOf]
  have : (0 : Word) = BitVec.toFin (0 : BitVec 64) := rfl
  rw [this, List.getD_map]
  rfl

theorem getD_bytes (l : List U8) (k : ℕ) : ((bytes l).getD k 0).val = (l.getD k 0#u8).val := by
  have : (0 : Fin 256) = byte 0#u8 := rfl
  rw [bytes, this, List.getD_map]
  rfl

theorem wd_from_le_bytes (l : List U8) (i : ℕ) (a : Std.Array U8 8#usize)
    (h : ∀ k < 8, a.val[k]! = l.getD (8 * i + k) 0#u8) :
    wd (core.num.U64.from_le_bytes a) = (wordsOf (bytes l)).getD i 0 := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_wordsOf, getD_bytes]
  by_cases hj : j < 64
  · have e := BitVec.fromLEBytes_getElem! (a.val.map U8.bv) j
    have hl : a.val.length = 8 := by simp
    rw [← h (j / 8) (by omega)]
    have h8 : j / 8 < a.val.length := by omega
    rw [getElem!_pos (a.val.map U8.bv) (j / 8) (by simpa using h8), List.getElem_map,
      getElem!_pos _ j (by simp [hl]; omega)] at e
    rw [getElem!_pos a.val (j / 8) h8]
    simp only [hj, decide_true, Bool.true_and]
    exact e
  · have : (wd (core.num.U64.from_le_bytes a)).val < 2 ^ j :=
      lt_of_lt_of_le (Fin.isLt _) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow this]
    simp [hj]

theorem sum_take_succ (l : List ℕ) {i : ℕ} (hi : i < l.length) :
    (l.take (i + 1)).sum = (l.take i).sum + l.getD i 0 := by
  rw [List.take_add_one, List.sum_append, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  simp

theorem sum_take_le (l : List ℕ) (i : ℕ) : (l.take i).sum ≤ l.sum := by
  conv_rhs => rw [← List.take_append_drop i l, List.sum_append]
  omega

theorem sum_eq_range (l : List ℕ) : l.sum = ∑ j ∈ range l.length, l.getD j 0 := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.sum_cons, List.length_cons, sum_range_succ', ih, add_comm]; simp

def vals (com : Words Nw) : List ℕ := com.1.map Fin.val

theorem getD_vals (com : Words Nw) (i : ℕ) : (vals com).getD i 0 = (com.at i).val := by
  have : (0 : ℕ) = Fin.val (0 : Word) := rfl
  rw [vals, this, List.getD_map]
  rfl

@[simp] theorem length_vals (com : Words Nw) : (vals com).length = com.1.length := by simp [vals]

theorem indicesOf_eq (com : Words Nw) : listSize com = (vals com).getD 0 0 >>> 32 := by
  rw [getD_vals, Nat.shiftRight_eq_div_pow]; rfl

theorem unitOf_iff (com : Words Nw) :
    unitOf com ↔ ((vals com).getD 0 0 >>> 8) &&& 1 = 1 := by
  rw [getD_vals, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; rfl

theorem spare_iff (w : ℕ) : w &&& 0xfffffe00 = 0 ↔ w % 2 ^ 32 < 2 ^ 9 := by
  have := and_not_eq_zero (w := 32) (x := w) (y := 2 ^ 9 - 1) (by norm_num)
  rw [show 2 ^ 32 - 1 - (2 ^ 9 - 1) = 0xfffffe00 by norm_num] at this
  rw [this]
  constructor
  · intro h
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [Nat.testBit_mod_two_pow]
    by_cases a : i < 32
    · cases b : w.testBit i
      · simp
      · have := h i a b
        rw [Nat.testBit_two_pow_sub_one] at this
        simp at this; omega
    · simp [a]
  · intro h z hz hb
    rw [Nat.testBit_two_pow_sub_one]
    by_contra a
    have := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (show 9 ≤ z by simpa using a)))
    rw [Nat.testBit_mod_two_pow] at this
    simp [hz, hb] at this

def weights (com : Words Nw) : List ℕ := (vals com).drop 15

theorem getD_weights (com : Words Nw) (j : ℕ) :
    (weights com).getD j 0 = (com.at (15 + j)).val := by
  rw [← getD_vals, weights]; simp [List.getD_eq_getElem?_getD]

theorem forall_mem_iff_getD {l : List ℕ} {P : ℕ → Prop} :
    (∀ x ∈ l, P x) ↔ ∀ j < l.length, P (l.getD j 0) := by
  rw [List.forall_mem_iff_getElem]
  exact forall₂_congr fun j hj => by rw [List.getD_eq_getElem _ _ hj]

open Classical in
theorem totalOf_eq {com : Words Nw}
    (hl : com.1.length = 15 + if unitOf com then 0 else listSize com) :
    totalOf com = if unitOf com then listSize com else (weights com).sum := by
  unfold totalOf weightOf
  split_ifs with h
  · simp
  · rw [if_neg h] at hl
    rw [sum_eq_range, show (weights com).length = listSize com by simp [weights, hl]]
    exact sum_congr rfl fun j _ => (getD_weights com j).symm

def weightTo (f : ℕ → ℕ) (S : Finset ℕ) (m : ℕ) : ℕ := ∑ i ∈ range m, if i ∈ S then f i else 0

@[simp] theorem weightTo_zero (f : ℕ → ℕ) (S : Finset ℕ) : weightTo f S 0 = 0 := rfl

theorem weightTo_succ (f : ℕ → ℕ) (S : Finset ℕ) (m : ℕ) :
    weightTo f S (m + 1) = weightTo f S m + if m ∈ S then f m else 0 := sum_range_succ _ _

theorem weightTo_le (f : ℕ → ℕ) (S : Finset ℕ) {m n : ℕ} (h : m ≤ n) :
    weightTo f S m ≤ ∑ i ∈ range n, f i :=
  (sum_le_sum fun i _ => by split_ifs <;> simp).trans (sum_le_sum_of_subset (range_mono h))

theorem weightTo_all (f : ℕ → ℕ) {S : Finset ℕ} {n : ℕ} (h : ∀ i ∈ S, i < n) :
    weightTo f S n = ∑ i ∈ S, f i := by
  rw [weightTo, ← sum_filter]
  congr 1; ext i; simpa using h i

theorem sum_map_rising (f : ℕ → ℕ) {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    (l.map f).sum = ∑ i ∈ l.toFinset, f i :=
  (List.sum_toFinset f (hl.imp ne_of_lt)).symm

end Refine.Aggregate.Math.Check
