import Refine.GlazeLasting.Statement.Matrix
/-! # K2 bounds the matrix -/
noncomputable section
namespace Refine.GlazeLasting.Matrix
open Finset

/-- A symmetric square whose diagonal outweighs its rows has no negative value. -/
theorem dominant_nonneg {n : ℕ} (R : ℕ → ℕ → ℝ) (sym : ∀ i < n, ∀ j < n, R i j = R j i) (dom : ∀ i < n, ∑ j ∈ (range n).erase i, |R i j| ≤ R i i) (x : ℕ → ℝ) :
    0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, R i j * x i * x j := by
  set S : ℕ → ℕ → ℝ := fun i j => if j = i then 0 else |R i j| with hS
  have row i (hi : i ∈ range n) : ∑ j ∈ range n, S i j ≤ R i i := by
    rw [← add_sum_erase _ _ hi, sum_congr rfl (g := fun j => |R i j|) fun j m => if_neg (ne_of_mem_erase m)]
    simpa [hS] using dom i (mem_range.1 hi)
  have low i j : (if j = i then R i i * x i ^ 2 else 0) - S i j * (x i ^ 2 + x j ^ 2) / 2 ≤ R i j * x i * x j := by
    simp only [hS]; split
    · next c => subst c; nlinarith
    · have a := neg_abs_le (R i j * (x i * x j)); rw [abs_mul] at a
      have b : |x i * x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := abs_le.2 ⟨by nlinarith [sq_nonneg (x i + x j)], by nlinarith [sq_nonneg (x i - x j)]⟩
      nlinarith [mul_le_mul_of_nonneg_left b (abs_nonneg (R i j))]
  refine le_trans ?_ (sum_le_sum fun i _ => sum_le_sum fun j _ => low i j)
  have swap : ∑ i ∈ range n, ∑ j ∈ range n, S i j * x j ^ 2 = ∑ i ∈ range n, ∑ j ∈ range n, S i j * x i ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by simp only [hS, sym j (mem_range.1 hj) i (mem_range.1 hi), eq_comm (a := i)]
  simp only [sum_sub_distrib, mul_add, add_div, sum_add_distrib, ← sum_div, swap, add_halves]
  rw [← sum_sub_distrib]
  refine sum_nonneg fun i hi => ?_
  rw [sum_ite_eq' (range n) i, if_pos hi, ← sum_mul]
  nlinarith [row i hi, sq_nonneg (x i)]
theorem square_sum (n m : ℕ) (a : ℕ → ℕ → ℝ) (x : ℕ → ℝ) :
    ∑ i ∈ range n, ∑ j ∈ range n, (∑ k ∈ range m, a i k * a j k) * x i * x j = ∑ k ∈ range m, (∑ i ∈ range n, a i k * x i) ^ 2 := by
  simp only [pow_two, sum_mul_sum]
  rw [sum_comm (s := range m)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := range m)]
  exact sum_congr rfl fun j _ => by rw [sum_mul, sum_mul]; exact sum_congr rfl fun k _ => by ring
theorem bounds : Bounds := by
  rintro G n len ⟨L, -, dom⟩ x
  have inn (i : ℕ) (hi : i < 48) (j : ℕ) : (inner G[i]! G[j]! : ℝ) = ∑ c ∈ range n, (((G[i]!)[c]! : ℤ) : ℝ) * (((G[j]!)[c]! : ℤ) : ℝ) := by
    rw [inner, len i hi]; push_cast; rfl
  have key := dominant_nonneg (n := 48) (fun i j => (shifted G i j : ℝ) - ∑ k ∈ range 48, (L i k : ℝ) * L j k) (fun i hi j hj => by
    simp only [shifted, Int.cast_mul, Int.cast_sub, inn i hi, inn j hj, eq_comm (a := i)]
    rw [sum_congr rfl fun _ _ => mul_comm _ _, sum_congr rfl (f := fun k => (L i k : ℝ) * L j k) fun _ _ => mul_comm _ _]) (fun i hi => by exact_mod_cast dom i hi) x
  simp only [sub_mul, sum_sub_distrib] at key
  rw [square_sum 48 48 fun i k => (L i k : ℝ)] at key
  have pos : 0 ≤ ∑ k ∈ range 48, (∑ i ∈ range 48, (L i k : ℝ) * x i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have whole : ∑ i ∈ range 48, ∑ j ∈ range 48, (shifted G i j : ℝ) * x i * x j =
      2 ^ 40 * (6 * 2 ^ 28 * ∑ r ∈ range 48, x r ^ 2 - 5 * ∑ c ∈ range n, (∑ r ∈ range 48, (((G[r]!)[c]! : ℤ) : ℝ) * x r) ^ 2) := by
    rw [← square_sum 48 n fun i c => (((G[i]!)[c]! : ℤ) : ℝ)]
    simp only [mul_sub, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [show (2 : ℝ) ^ 40 * (6 * 2 ^ 28 * x i ^ 2) = ∑ j ∈ range 48, if i = j then 2 ^ 40 * (6 * 2 ^ 28 * x i ^ 2) else 0 by rw [sum_ite_eq, if_pos hi], ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [shifted, Int.cast_mul, Int.cast_sub, inn i (mem_range.1 hi)]
    split
    · next c => subst c; push_cast; ring
    · push_cast; ring
  rw [whole] at key
  nlinarith
end Refine.GlazeLasting.Matrix
