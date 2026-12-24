import Mathlib

open Finset

namespace Mldsa.LawG.VG.VgnumP

def eLB (y : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => eLB y n + y ^ n / (n.factorial : ℚ)

def eUB (x : ℚ) (n : ℕ) : ℚ := eLB x n + x ^ n * ((n + 1 : ℕ) : ℚ) / ((n.factorial : ℚ) * n)

lemma eLB_cast (y : ℚ) (n : ℕ) :
    ((eLB y n : ℚ) : ℝ) = ∑ i ∈ range n, (y : ℝ) ^ i / (i.factorial : ℝ) := by
  induction n with
  | zero => simp [eLB]
  | succ n ih => rw [eLB, sum_range_succ, ← ih]; push_cast; ring

lemma eLB_le {y : ℚ} (hy : 0 ≤ y) (n : ℕ) : ((eLB y n : ℚ) : ℝ) ≤ Real.exp y := by
  rw [eLB_cast]; exact Real.sum_le_exp_of_nonneg (by exact_mod_cast hy) n

lemma exp_le_eUB {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 1) {n : ℕ} (hn : 0 < n) :
    Real.exp x ≤ ((eUB x n : ℚ) : ℝ) := by
  have hx0 : (0 : ℝ) ≤ x := by exact_mod_cast h0
  have hx1 : (x : ℝ) ≤ 1 := by exact_mod_cast h1
  have h := Real.exp_bound (x := (x : ℝ)) (by rw [abs_of_nonneg hx0]; exact hx1) hn
  have h2 := (abs_le.1 h).2
  rw [abs_of_nonneg hx0] at h2
  rw [eUB]; push_cast; rw [eLB_cast]
  have e : ((n.succ : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [e] at h2
  have : (x : ℝ) ^ n * (((n : ℝ) + 1) / ((n.factorial : ℝ) * n)) =
      (x : ℝ) ^ n * ((n : ℝ) + 1) / ((n.factorial : ℝ) * n) := by ring
  linarith

lemma exp_neg_le_inv {y : ℚ} (hy : 0 ≤ y) {n : ℕ} (hn : 0 < eLB y n) :
    Real.exp (-(y : ℝ)) ≤ 1 / ((eLB y n : ℚ) : ℝ) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by exact_mod_cast hn) (eLB_le hy n)

lemma exp_le_sq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg h0]; exact h1)
  have := (abs_le.1 h).2
  linarith

lemma one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

end Mldsa.LawG.VG.VgnumP
