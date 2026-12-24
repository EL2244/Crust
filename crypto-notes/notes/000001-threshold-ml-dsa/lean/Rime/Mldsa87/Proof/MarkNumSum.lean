import Mathlib
noncomputable section
namespace Rime.Lemmas.OneRound.Mark.Sums
open Finset Real

theorem tele (x : ℝ) (k : ℕ) : 2 * sin x * ∑ r ∈ range k, cos (2 * r * x) = sin ((2 * k - 1) * x) + sin x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a : (2 * ((k + 1 : ℕ) : ℝ) - 1) * x = 2 * k * x + x := by push_cast; ring
    have b : (2 * (k : ℝ) - 1) * x = 2 * k * x - x := by ring
    rw [sum_range_succ, mul_add, ih, a, b, sin_add, sin_sub]; ring
theorem sin_pos {n m : ℕ} (h0 : 0 < m) (h : m < n) : 0 < sin (m * π / n) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast h0.trans h
  have : (m : ℝ) < n := by exact_mod_cast h
  refine sin_pos_of_pos_of_lt_pi (by have := pi_pos; positivity) ?_
  rw [div_lt_iff₀ n0]; nlinarith [pi_pos]
theorem cos_sum {n m : ℕ} (h0 : 0 < m) (h : m < n) : ∑ j ∈ range n, cos (2 * j * (m * π / n)) = 0 := by
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast (h0.trans h).ne'
  have t := tele (m * π / n) n
  have a : (2 * (n : ℝ) - 1) * (m * π / n) = m * (2 * π) - m * π / n := by field_simp
  rw [a, sin_nat_mul_two_pi_sub, neg_add_cancel] at t
  exact (mul_eq_zero.1 t).resolve_left (by have := sin_pos h0 h; positivity)
theorem cos_rest {n r : ℕ} (h : r < n) : ∑ j ∈ Ico 1 n, cos (2 * r * (j * π / n)) = if r = 0 then (n : ℝ) - 1 else -1 := by
  split_ifs with h0
  · subst h0; simp [Nat.cast_sub (show 1 ≤ n by omega)]
  · have t := cos_sum (Nat.pos_of_ne_zero h0) h
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)] at t
    simp only [Nat.cast_zero, mul_zero, zero_mul, cos_zero, zero_add] at t
    rw [sum_congr rfl fun (j : ℕ) _ => show cos (2 * r * (j * π / n)) = cos (2 * j * (r * π / n)) by congr 1; ring]
    linarith
theorem ratio {n : ℕ} (m : ℕ) (h : m ≤ n) :
    ∑ j ∈ Ico 1 n, sin (m * (j * π / n)) ^ 2 / sin (j * π / n) ^ 2 = m * (n - m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have step (j : ℕ) (hj : j ∈ Ico 1 n) : sin ((m + 1 : ℕ) * (j * π / n)) ^ 2 / sin (j * π / n) ^ 2 =
        sin (m * (j * π / n)) ^ 2 / sin (j * π / n) ^ 2 + (2 * ∑ r ∈ range (m + 1), cos (2 * r * (j * π / n)) - 1) := by
      have p := sin_pos (mem_Ico.1 hj).1 (mem_Ico.1 hj).2
      have t := tele (j * π / n) (m + 1)
      generalize j * π / n = x at *
      have a : (2 * ((m + 1 : ℕ) : ℝ) - 1) * x = (m * x + x) + m * x := by push_cast; ring
      have b : ((m + 1 : ℕ) : ℝ) * x = m * x + x := by push_cast; ring
      rw [a] at t; rw [b]
      generalize ∑ r ∈ range (m + 1), cos (2 * r * x) = c at *
      have k : sin (m * x + x) ^ 2 = sin (m * x) ^ 2 + sin (m * x + x + m * x) * sin x := by
        rw [sin_add (m * x + x), sin_add, cos_add]
        linear_combination (sin (m * x)) ^ 2 * sin_sq_add_cos_sq x
      rw [k]; generalize sin (m * x + x + m * x) = y at *
      field_simp
      linear_combination (-sin x) * t
    rw [sum_congr rfl step, sum_add_distrib, ih (by omega), sum_sub_distrib, ← mul_sum, sum_comm,
      sum_congr rfl fun r hr => cos_rest (n := n) (r := r) (by have := mem_range.1 hr; omega), sum_range_succ']
    simp [Nat.cast_sub (show 1 ≤ n by omega)]
    ring
theorem sum_mul_sub (a : ℝ) (k : ℕ) : ∑ m ∈ range k, (m : ℝ) * (a - m) = a * k * (k - 1) / 2 - (k - 1) * k * (2 * k - 1) / 6 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
theorem weights {n : ℕ} (h : 0 < n) : ∑ j ∈ Ico 1 n, 1 / sin (j * π / n) ^ 2 = ((n : ℝ) ^ 2 - 1) / 3 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast h
  have half (j : ℕ) (hj : j ∈ Ico 1 n) : ∑ m ∈ range n, sin (m * (j * π / n)) ^ 2 / sin (j * π / n) ^ 2 =
      n / 2 * (1 / sin (j * π / n) ^ 2) := by
    have c := cos_sum (mem_Ico.1 hj).1 (mem_Ico.1 hj).2
    rw [← sum_div, sum_congr rfl fun (m : ℕ) _ => show sin (m * (j * π / n)) ^ 2 = 1 / 2 - cos (2 * m * (j * π / n)) / 2 by
      rw [mul_assoc 2, cos_two_mul, cos_sq']; ring, sum_sub_distrib, ← sum_div, ← sum_div, c]
    simp; ring
  have all := sum_congr rfl half
  rw [sum_comm, sum_congr rfl fun m hm => ratio m (mem_range.1 hm).le, sum_mul_sub, ← mul_sum] at all
  refine mul_left_cancel₀ (show (n : ℝ) / 2 ≠ 0 by positivity) (all.symm.trans (by ring))
end Rime.Lemmas.OneRound.Mark.Sums
