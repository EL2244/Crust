import Moulin.Proof.Nonce.RemChkX
import Moulin.Proof.Renyi.NumA

open MeasureTheory Finset Real
open scoped Nat

namespace Moulin.Proof.Nonce.Hrem
open Moulin.Proof.Renyi

lemma list_sum_range {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

lemma zE_large (j : ℕ) (hj : j < 14) : zE (j + 8) = zq.getD j 0 ∧ XE (j + 8) = Xq j := by
  have h := ext_large
  rw [List.all_eq_true] at h
  have := h j (List.mem_range.2 hj)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

lemma zE_small (i : ℕ) (hi : i < 8) : 0 < zE i ∧ zE i ≤ 1 / 2 ∧
    ∑ j ∈ range 39, ubq (j + 2) * zE i ^ (2 * (j + 2)) + (2 * zE i) ^ 81 * Xq 0 ≤ XE i := by
  have h := ext_small
  rw [List.all_eq_true] at h
  have := h i (List.mem_range.2 hi)
  simp only [extOK, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  rw [list_sum_range] at h3
  exact ⟨h1, h2, h3⟩

lemma zq0 : zq.getD 0 0 = 1 / 2 := by decide +kernel

theorem X_ext {d : ℕ → ℝ} (hd : DBH d) (i : ℕ) (hi : i < 22) (n : ℕ) :
    ∑ k ∈ range n, d k ^ 2 * ((zE i : ℚ) : ℝ) ^ k ≤ ((XE i : ℚ) : ℝ) := by
  by_cases h8 : 8 ≤ i
  · obtain ⟨e1, e2⟩ := zE_large (i - 8) (by omega)
    rw [show i - 8 + 8 = i by omega] at e1 e2
    rw [e1, e2]
    exact hd.X (i - 8) (by simp [zq]; omega) n
  · obtain ⟨h0, h1, h2⟩ := zE_small i (by omega)
    set z : ℝ := ((zE i : ℚ) : ℝ) with hz
    have hz0 : 0 < z := by rw [hz]; exact_mod_cast h0
    have hz1 : 2 * z ≤ 1 := by
      have : ((zE i : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast h1
      norm_num at this
      rw [hz]; linarith
    have term : ∀ k, d k ^ 2 * z ^ k ≤ (if k ≤ 80 then d k ^ 2 * z ^ k else 0) +
        (2 * z) ^ 81 * (d k ^ 2 * (1 / 2 : ℝ) ^ k) := by
      intro k
      split_ifs with hk
      · have : 0 ≤ (2 * z) ^ 81 * (d k ^ 2 * (1 / 2 : ℝ) ^ k) := by positivity
        linarith
      · have e : z ^ k = (2 * z) ^ k * (1 / 2 : ℝ) ^ k := by
          rw [← mul_pow]; congr 1; ring
        have hle : (2 * z) ^ k ≤ (2 * z) ^ 81 :=
          pow_le_pow_of_le_one (by positivity) hz1 (by omega)
        rw [e, zero_add]
        have : 0 ≤ d k ^ 2 * (1 / 2 : ℝ) ^ k := by positivity
        nlinarith
    have s1 : ∑ k ∈ range n, (if k ≤ 80 then d k ^ 2 * z ^ k else 0) ≤
        ∑ k ∈ range 81, d k ^ 2 * z ^ k := by
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => by positivity
      simp only [mem_filter, mem_range] at hk ⊢; omega
    have s2 : ∑ k ∈ range 81, d k ^ 2 * z ^ k =
        ∑ j ∈ range 39, d (2 * (j + 2)) ^ 2 * z ^ (2 * (j + 2)) := by
      rw [show (81 : ℕ) = 2 * 40 + 1 by norm_num,
        Num.sum_even (fun k => d k ^ 2 * z ^ k) (fun k hk => by simp [hd.odd k hk]) 40]
      rw [show (40 + 1 : ℕ) = 2 + 39 by norm_num, sum_range_add]
      have e2 : ∑ x ∈ range 2, d (2 * x) ^ 2 * z ^ (2 * x) = 0 := by
        simp [sum_range_succ, hd.d0, hd.d2]
      rw [e2, zero_add]
      refine sum_congr rfl fun j _ => ?_
      rw [add_comm 2 j]
    have s3 : ∑ j ∈ range 39, d (2 * (j + 2)) ^ 2 * z ^ (2 * (j + 2)) ≤
        ∑ j ∈ range 39, ((ubq (j + 2) : ℚ) : ℝ) * z ^ (2 * (j + 2)) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
        (hd.le (j + 2) (by omega) (by simp at hj; omega)) (by positivity)
    have s4 : ∑ k ∈ range n, (2 * z) ^ 81 * (d k ^ 2 * (1 / 2 : ℝ) ^ k) ≤
        (2 * z) ^ 81 * ((Xq 0 : ℚ) : ℝ) := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := hd.X 0 (by simp [zq]) n
      rw [zq0] at this
      simpa using this
    have h2' : ((∑ j ∈ range 39, ubq (j + 2) * zE i ^ (2 * (j + 2)) +
        (2 * zE i) ^ 81 * Xq 0 : ℚ) : ℝ) ≤ ((XE i : ℚ) : ℝ) := by exact_mod_cast h2
    push_cast at h2'
    calc ∑ k ∈ range n, d k ^ 2 * z ^ k
        ≤ ∑ k ∈ range n, ((if k ≤ 80 then d k ^ 2 * z ^ k else 0) +
          (2 * z) ^ 81 * (d k ^ 2 * (1 / 2 : ℝ) ^ k)) := sum_le_sum fun k _ => term k
      _ = ∑ k ∈ range n, (if k ≤ 80 then d k ^ 2 * z ^ k else 0) +
          ∑ k ∈ range n, (2 * z) ^ 81 * (d k ^ 2 * (1 / 2 : ℝ) ^ k) := sum_add_distrib
      _ ≤ _ := by
          refine le_trans (add_le_add (s1.trans (s2 ▸ s3)) s4) ?_
          rw [hz]; exact h2'

end Moulin.Proof.Nonce.Hrem
