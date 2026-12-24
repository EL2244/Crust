import Mathlib

open MeasureTheory Finset
open scoped ENNReal

namespace Moulin.Proof.Renyi

theorem pow_taylor (a : ℕ) {d D : ℝ} (h1 : -1 ≤ d) (hD : |d| ≤ D) :
    (1 + d) ^ (a + 2) ≤ 1 + (a + 2) * d + ((a + 2) * (a + 1) / 2) * d ^ 2 * (1 + D) ^ a := by
  have hD0 : 0 ≤ D := (abs_nonneg d).trans hD
  have hdD : d ≤ D := (le_abs_self d).trans hD
  have h0 : 0 ≤ 1 + d := by linarith
  induction a with
  | zero => simp; nlinarith
  | succ n ih =>
    have hp : 1 ≤ (1 + D) ^ n := one_le_pow₀ (by linarith)
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have e1 : (1 + d) ^ (n + 1 + 2) = (1 + d) * (1 + d) ^ (n + 2) := by ring
    rw [e1]
    have h2 := mul_le_mul_of_nonneg_left ih h0
    refine h2.trans ?_
    push_cast
    set P := (1 + D) ^ n with hP
    have e2 : (1 + D) ^ (n + 1) = P * (1 + D) := by rw [hP]; ring
    rw [e2]
    have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
    have t1 : (1 + d) * (((n:ℝ) + 2) * (n + 1) / 2 * d ^ 2 * P)
        ≤ (1 + D) * (((n:ℝ) + 2) * (n + 1) / 2 * d ^ 2 * P) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have t2 : ((n:ℝ) + 2) * d ^ 2 ≤ ((n:ℝ) + 2) * d ^ 2 * (P * (1 + D)) := by
      have : 1 ≤ P * (1 + D) := by nlinarith
      have h3 : 0 ≤ ((n:ℝ) + 2) * d ^ 2 := by positivity
      nlinarith
    nlinarith

end Moulin.Proof.Renyi
