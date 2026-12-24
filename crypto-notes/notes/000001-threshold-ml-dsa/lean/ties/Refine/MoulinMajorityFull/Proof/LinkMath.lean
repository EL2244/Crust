import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.Sort
namespace Refine.MoulinMajorityFull.LinkMath
open Finset

def differ {w : ℕ} (a b : List (BitVec w)) (k : ℕ) : BitVec w :=
  ((List.range k).map fun i => a[i]! ^^^ b[i]!).foldl (· ||| ·) 0

theorem differ_zero {w : ℕ} (a b : List (BitVec w)) : differ a b 0 = 0 := rfl

theorem differ_succ {w : ℕ} (a b : List (BitVec w)) (k : ℕ) :
    differ a b (k + 1) = differ a b k ||| (a[k]! ^^^ b[k]!) := by
  simp [differ, List.range_succ, List.foldl_append]

theorem or_xor_eq_zero {w : ℕ} (x y z : BitVec w) : (x ||| (y ^^^ z)) = 0 ↔ x = 0 ∧ y = z := by
  constructor
  · intro h
    have hx : x = 0 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := congrArg (fun v => v.getLsbD i) h; simp at this; simp [this.1]
    have hyz : y ^^^ z = 0 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := congrArg (fun v => v.getLsbD i) h; simp at this; simp [this.2]
    exact ⟨hx, by simpa using hyz⟩
  · rintro ⟨rfl, rfl⟩; simp

theorem differ_eq_zero {w : ℕ} (a b : List (BitVec w)) (k : ℕ) :
    differ a b k = 0 ↔ ∀ i < k, a[i]! = b[i]! := by
  induction k with
  | zero => simp [differ_zero]
  | succ k ih =>
    rw [differ_succ, or_xor_eq_zero, ih]
    constructor
    · rintro ⟨h, hk⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h i hi
      · exact hk
    · intro h; exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩

theorem differ_length_eq_zero {w : ℕ} (a b : List (BitVec w)) (h : a.length = b.length) :
    differ a b a.length = 0 ↔ a = b := by
  rw [differ_eq_zero]
  constructor
  · intro hab
    apply List.ext_getElem h
    intro i h1 h2
    have := hab i h1
    simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this
  · rintro rfl i _; rfl

def bitOf (ok : Bool) (c : ℕ) : BitVec 64 := (if ok then 1#64 else 0#64) <<< c

def owed (l : List ℕ) : BitVec 64 := l.foldl (fun m c => m ||| bitOf true c) 0

theorem owed_take_succ (l : List ℕ) (k : ℕ) (h : k < l.length) :
    owed (l.take (k + 1)) = owed (l.take k) ||| bitOf true l[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp only [owed, Option.toList, List.foldl_append, List.foldl_cons, List.foldl_nil]

def othersUpTo (a m p : ℕ) : List ℕ := (List.range' a m).filter (· ≠ p)

theorem othersUpTo_zero (a p : ℕ) : othersUpTo a 0 p = [] := rfl

theorem othersUpTo_succ (a m p : ℕ) :
    othersUpTo a (m + 1) p = othersUpTo a m p ++ (if a + m ≠ p then [a + m] else []) := by
  unfold othersUpTo
  rw [List.range'_concat, List.filter_append]
  by_cases h : a + m = p <;> simp [h]

theorem mem_othersUpTo (a m p x : ℕ) : x ∈ othersUpTo a m p ↔ a ≤ x ∧ x < a + m ∧ x ≠ p := by
  simp [othersUpTo, List.mem_range'_1, and_assoc]

theorem othersUpTo_sorted (a m p : ℕ) : (othersUpTo a m p).Pairwise (· < ·) :=
  (List.pairwise_lt_range' (s := a) (n := m)).filter _

theorem othersUpTo_nodup (a m p : ℕ) : (othersUpTo a m p).Nodup :=
  (othersUpTo_sorted a m p).imp Nat.ne_of_lt

theorem othersUpTo_toFinset (a m p : ℕ) : (othersUpTo a m p).toFinset = (Finset.Ico a (a + m)).erase p := by
  ext x; simp [mem_othersUpTo, and_comm, and_left_comm]

variable {A : Type} [AddCommGroup A]

def padOn (i : ℕ) (s : Finset ℕ) (low high : ℕ → A) : A :=
  if i ∈ s then ∑ j ∈ s.erase i, (if i < j then low j else -high j) else 0

def padTerm (i : ℕ) (l : List ℕ) (low high : ℕ → A) (k : ℕ) : A :=
  if i < l[k]! then low l[k]! else -high l[k]!

theorem sum_range_getElem! (f : ℕ → A) (l : List ℕ) : ∑ k ∈ range l.length, f l[k]! = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]
    simp

theorem sum_padTerm (i : ℕ) (l : List ℕ) (low high : ℕ → A) (hl : l.Nodup) :
    ∑ k ∈ range l.length, padTerm i l low high k = ∑ j ∈ l.toFinset, (if i < j then low j else -high j) := by
  rw [List.sum_toFinset _ hl]
  exact sum_range_getElem! (fun j => if i < j then low j else -high j) l

theorem pad_others (i a m : ℕ) (low high : ℕ → A) (hi : a ≤ i ∧ i < a + m) :
    ∑ k ∈ range (othersUpTo a m i).length, padTerm i (othersUpTo a m i) low high k =
      padOn i (Finset.Ico a (a + m)) low high := by
  rw [sum_padTerm _ _ _ _ (othersUpTo_nodup a m i), othersUpTo_toFinset, padOn, if_pos (by simp; omega)]

end Refine.MoulinMajorityFull.LinkMath
