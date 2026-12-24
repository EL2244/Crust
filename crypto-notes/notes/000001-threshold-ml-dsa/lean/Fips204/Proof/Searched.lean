import Fips204.Statement.Searched
import Fips204.Proof.LatticesQuantumSize
import Fips204.Proof.SamplersBall
import Mathlib.Analysis.Complex.ExponentialBounds
/-! # The search among challenges -/
noncomputable section
namespace Fips204.Sizes
open Common Common.Ladder Quantum
set_option exponentiation.threshold 1000

theorem le_grow {x e p : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e) (hp : 0 ≤ p) : p ≤ grow x e p := by
  have := Real.sq_sqrt (add_nonneg hp he)
  rw [grow]; nlinarith [Real.sqrt_nonneg (p + e)]
theorem le_bound (G b q d h N p) (hp : 0 ≤ p) : p ≤ quantumBound G b q d h N p := by
  have i0 : 0 ≤ irregular G b := ENNReal.toReal_nonneg
  have m0 : 0 ≤ matrixFails G b := ENNReal.toReal_nonneg
  have k0 : 0 ≤ keyFails b := ENNReal.toReal_nonneg
  have n0 : 0 ≤ inner G b q d h N := by rw [inner]; positivity
  have o0 : 0 ≤ outer q d N := by rw [outer]; positivity
  have c0 (n : ℕ) : 0 ≤ ((sharp q d h).under (2 * ·) 0).collide 1 n (1 / 2 ^ 512) := by
    have i : max (2 * (2 : ℝ) - 1) 0 = 3 := by norm_num
    simp only [Gains.under, sharp, mul_zero, add_zero, mul_one, Nat.cast_ofNat, i]
    refine le_min (le_min ?_ ?_) ?_
    · rw [collisionBound]; positivity
    · rw [collisionBound]; positivity
    · simp only [Hybrid.factor]; positivity
  refine le_trans ?_ (le_grow o0 (add_nonneg n0 i0) (sq_nonneg _))
  have e0 : (0 : ℝ) ≤ 1 / 2 ^ 6142 := by positivity
  simp only [stockBound]
  generalize (1 : ℝ) / 2 ^ 6142 = ε at e0
  have c := c0 ((2 * b.tries + 3) * N + 7)
  generalize ((sharp q d h).under (2 * ·) 0).collide 1 ((2 * b.tries + 3) * N + 7) (1 / 2 ^ 512) = c' at c
  simp only [Gains.under, sharp, Gains.quantum, mul_zero, add_zero, mul_one, Nat.cast_ofNat]
  refine le_trans (le_trans ?_ (le_grow ?_ ?_ ?_)) (le_grow ?_ ?_ (sq_nonneg _))
  · linarith [show (0 : ℝ) ≤ 1 / 2 ^ 512 by positivity]
  all_goals positivity
theorem count : ((challenges ml65.tau).card : ℝ) = Nat.choose 256 49 * 2 ^ 49 := by
  rw [Fips204.Count.card_challenges, Nat.cast_mul, Nat.cast_pow]; rfl
theorem count_between : (2 : ℝ) ^ 225 ≤ Nat.choose 256 49 * 2 ^ 49 ∧ (Nat.choose 256 49 * 2 ^ 49 : ℝ) ≤ 128 / 100 * 2 ^ 225 := by
  have : 2 ^ 225 ≤ Nat.choose 256 49 * 2 ^ 49 ∧ 100 * (Nat.choose 256 49 * 2 ^ 49) ≤ 128 * 2 ^ 225 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  generalize Nat.choose 256 49 = c at this
  have a : (2 ^ 225 : ℝ) ≤ c * 2 ^ 49 := by exact_mod_cast this.1
  have b : (100 * (c * 2 ^ 49) : ℝ) ≤ 128 * 2 ^ 225 := by exact_mod_cast this.2
  exact ⟨a, by linarith⟩
theorem search_values (dq : ℕ) : (2 ^ 128 ≤ dq → 1 / 2 ^ 100 ≤ search (dq / 4)) ∧ (2 ^ 192 ≤ dq → 1 / 2 ^ 36 ≤ search (dq / 4)) ∧
    (2 ^ 227 ≤ dq → 1 / 2 ≤ search (dq / 4)) ∧ (2 ^ 230 ≤ dq → 99 / 100 ≤ search (dq / 4)) ∧ search (dq / 4) ≤ dq / 2 ^ 227 := by
  obtain ⟨lo, hi⟩ := count_between
  rw [search, count]
  generalize (Nat.choose 256 49 * 2 ^ 49 : ℝ) = C at lo hi
  have C0 : 0 < C := lt_of_lt_of_le (by positivity) lo
  have x1 : 1 / C ≤ 1 := (div_le_one C0).2 (le_trans (by norm_num) lo)
  have t4 : ((dq / 4 : ℕ) : ℝ) ≤ dq / 4 := Nat.cast_div_le
  have t0 (k : ℕ) (h : 2 ^ (k + 2) ≤ dq) : (2 : ℝ) ^ k ≤ (dq / 4 : ℕ) := by
    exact_mod_cast (Nat.le_div_iff_mul_le (by norm_num)).2 (by rw [pow_add] at h; exact h)
  generalize dq / 4 = t at t4 t0
  have up (u : ℝ) (h : u * C ≤ t) : (1 - 1 / C) ^ t ≤ Real.exp (-u) := by
    refine (pow_le_pow_left₀ (sub_nonneg.2 x1) (Real.one_sub_le_exp_neg _) t).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_neg, neg_le_neg_iff, mul_one_div, le_div_iff₀ C0]; exact h
  have inv (u v : ℝ) (hv : 0 < v) (h : 1 / v ≤ Real.exp u) : Real.exp (-u) ≤ v := by
    rw [Real.exp_neg]; exact inv_le_of_inv_le₀ hv (by rwa [← one_div])
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
  · have := (up (3 / 2 ^ 101) (le_trans (by linarith) (t0 126 h))).trans
      (inv _ (1 - 1 / 2 ^ 100) (by norm_num) (le_trans (by norm_num) (Real.add_one_le_exp _)))
    linarith
  · have := (up (3 / 2 ^ 37) (le_trans (by linarith) (t0 190 h))).trans
      (inv _ (1 - 1 / 2 ^ 36) (by norm_num) (le_trans (by norm_num) (Real.add_one_le_exp _)))
    linarith
  · have := (up (3 / 4) (le_trans (by linarith) (t0 225 h))).trans
      (inv _ (1 / 2) (by norm_num) (le_trans (by norm_num) (Real.quadratic_le_exp_of_nonneg (by norm_num))))
    linarith
  · have := (up 6 (le_trans (by linarith) (t0 228 h))).trans (inv _ (1 / 100) (by norm_num) (le_trans (by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (Real.sum_le_exp_of_nonneg (by norm_num) 5)))
    linarith
  · have b := one_add_mul_le_pow (a := -(1 / C)) (by linarith) t
    have : (t : ℝ) * (1 / C) ≤ dq / 4 * (1 / 2 ^ 225) :=
      mul_le_mul t4 (one_div_le_one_div_of_le (by positivity) lo) (by positivity) (by positivity)
    rw [← sub_eq_add_neg] at b
    linarith
theorem searched : Searched := by
  refine ⟨le_bound, search_values, fun G b q d h N p hp => ⟨fun k => ?_, fun k => ?_⟩⟩
  · have := ((search_values (d * q)).2.2.1 k).trans hp
    exact this.trans (le_bound G b q d h N p (le_trans (by norm_num) this))
  · have := ((search_values (d * q)).2.2.2.1 k).trans hp
    exact this.trans (le_bound G b q d h N p (le_trans (by norm_num) this))
end Fips204.Sizes
