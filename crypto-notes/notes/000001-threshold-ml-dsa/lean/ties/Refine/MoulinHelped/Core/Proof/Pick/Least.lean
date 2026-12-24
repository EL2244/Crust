import Refine.MoulinHelped.Core.Proof.Pick.Score
open Common Moulin.Proof
/-! # Offsets in the order of their scores -/
namespace Refine.Helped.Steer
open Rust moulin_core
open Finset Shared.Games
variable {n : ℕ} [NeZero n] (f : Fin n → ℕ)

def rank (k : Fin n) : ℕ := f k * n + k
omit [NeZero n] in
theorem rank_mod (k : Fin n) : rank f k % n = k := by
  rw [rank, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k.isLt]
omit [NeZero n] in
theorem rank_le_iff (k k' : Fin n) : rank f k ≤ rank f k' ↔ f k < f k' ∨ f k = f k' ∧ k ≤ k' := by
  have step {a b : Fin n} (h : f a < f b) : rank f a < rank f b := by
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
    have := a.isLt
    rw [Nat.succ_mul] at *; unfold rank; omega
  rcases lt_trichotomy (f k) (f k') with h | h | h
  · simp [h, (step h).le]
  · simp [rank, h]
  · have := step h
    constructor
    · omega
    · rintro (a | a) <;> omega
omit [NeZero n] in
theorem rank_injective : Function.Injective (rank f) := fun a b h =>
  Fin.ext (by rw [← rank_mod f a, h, rank_mod])

def order : List (Fin n) := (List.finRange n).mergeSort fun k k' => rank f k ≤ rank f k'
def nth (j : ℕ) : Fin n := (order f).getD j 0
def floor : ℕ → ℕ
  | 0 => 0
  | j + 1 => rank f (nth f j) + 1
omit [NeZero n] in
theorem order_length : (order f).length = n := by simp [order]
theorem nth_lt {i j : ℕ} (h : i < j) (hj : j < n) : rank f (nth f i) < rank f (nth f j) := by
  have le : (order f).Pairwise fun k k' => decide (rank f k ≤ rank f k') = true :=
    List.pairwise_mergeSort (fun a b c => by simp only [decide_eq_true_eq]; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  have nd : (order f).Nodup := (List.mergeSort_perm ..).nodup_iff.2 (List.nodup_finRange n)
  have hj' : j < (order f).length := (order_length f).symm ▸ hj
  have := List.pairwise_iff_getElem.1 (le.and nd) i j (h.trans hj') hj' h
  rw [nth, nth, List.getD_eq_getElem _ _ (h.trans hj'), List.getD_eq_getElem _ _ hj']
  exact lt_of_le_of_ne (of_decide_eq_true this.1) fun e => this.2 (rank_injective f e)
theorem nth_onto (k : Fin n) : ∃ i < n, nth f i = k := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem ((List.mergeSort_perm ..).mem_iff.2 (List.mem_finRange k) : k ∈ order f)
  exact ⟨i, order_length f ▸ hi, (List.getD_eq_getElem _ _ hi).trans e⟩
theorem floor_le {j : ℕ} (hj : j < n) : floor f j ≤ rank f (nth f j) := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j => exact nth_lt f (Nat.lt_succ_self j) hj
theorem nth_le {j : ℕ} (k : Fin n) (h : floor f j ≤ rank f k) (hj : j < n) : rank f (nth f j) ≤ rank f k := by
  obtain ⟨i, hi, rfl⟩ := nth_onto f k
  rcases lt_trichotomy i j with c | rfl | c
  · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 c with c | rfl
    · have := nth_lt f c (by omega); rw [floor] at h; omega
    · rw [floor] at h; omega
  · exact le_rfl
  · exact (nth_lt f c hi).le
theorem next_eq {j r top : ℕ} (hj : j < n) (high : ∀ k, rank f k < top)
    (found : r = top ∨ ∃ k, floor f j ≤ rank f k ∧ r = rank f k) (least : ∀ k, floor f j ≤ rank f k → r ≤ rank f k) :
    r = rank f (nth f j) := by
  have a := least _ (floor_le f hj)
  obtain rfl | ⟨k, hk, rfl⟩ := found
  · exact absurd (high _) (not_lt.2 a)
  · exact le_antisymm a (nth_le f k hk hj)

def scores (A : Mat) (wt : Digits) (k : Fin 8192) : ℕ := score (moved A wt k)
theorem least_eq {r : Row} (hr : r.near = 122) (A : Mat) (wt : Digits) (j : Fin 16) :
    Moulin.Proof.least r A wt j = nth (scores A wt) j := by
  unfold Moulin.Proof.least nth order
  simp only [score_eq hr, rank_le_iff, scores, Nat.cast_lt, Nat.cast_inj]
theorem rank_lt (A : Mat) (wt : Digits) (k : Fin 8192) : rank (scores A wt) k < 2 ^ 38 := by
  have := score_lt (moved A wt k)
  have := k.isLt
  unfold rank scores; omega
end Refine.Helped.Steer
