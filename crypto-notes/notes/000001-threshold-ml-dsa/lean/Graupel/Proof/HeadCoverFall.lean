import Graupel.Proof.HeadCoverTaylor
import Graupel.Proof.HeadSpec
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head.Cov
open Finset Real

theorem pow_succ_le {z Z : ℝ} (h0 : 0 ≤ z) (h : z ≤ Z) (n : ℕ) : z ^ (n + 1) ≤ Z ^ n * z := by
  rw [pow_succ]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h n) h0
theorem arg_le {x : ℝ} (h : |x| ≤ 1 / 60) (φ) : |x * unitValue φ| ≤ 6 := by
  have : |(unitValue φ : ℝ)| ≤ 339 := by exact_mod_cast unit_le φ
  rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg (unitValue φ : ℝ)]
theorem psi_le_poly {x : ℝ} (h : |x| ≤ 1 / 60) : unitTransform x ≤ ∑ m ∈ range 13, ([1, 0, -1 / 2, 0, 1 / 24, 0, -1 / 720, 0,
    1 / 40320, 0, -1 / 3628800, 0, 2 / 479001600].getD m 0 * x ^ m) * (moms.getD m 0 / 769 ^ 2) := by
  rw [← mean_poly]
  refine mean_mono fun φ => ?_
  have := (abs_le.1 (cos_taylor 6 (x * unitValue φ) (by exact_mod_cast arg_le h φ))).2
  simp only [sum_range_succ, sum_range_zero, Nat.factorial, List.getD_cons_zero, List.getD_cons_succ] at this ⊢
  push_cast at this; linarith
theorem psi_fall {x : ℝ} (h : |x| ≤ 0.012268) : |unitTransform x| ≤ exp (-(20342 / 5 * x ^ 2)) := by
  have z0 := sq_nonneg x
  have z : x ^ 2 ≤ 0.00015051 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have lo : 0 ≤ unitTransform x := by
    have : uniformMean (fun φ => 1 + -(x ^ 2 / 2) * (unitValue φ : ℝ) ^ 2) ≤ unitTransform x :=
      mean_mono fun φ => by linarith [one_sub_sq_div_two_le_cos (x := x * unitValue φ)]
    rw [mean_add, mean_mul, mean_const, mean_sq] at this; linarith
  have e := (abs_le.1 (Real.exp_bound (x := -(20342 / 5 * x ^ 2)) (n := 6)
    (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith) (by norm_num))).1
  rw [(show Even 6 by decide).pow_abs] at e
  have p := psi_le_poly (h.trans (by norm_num))
  simp only [sum_range_succ, sum_range_zero, Nat.factorial, List.getD_cons_zero, List.getD_cons_succ, moms] at e p
  push_cast at e p
  rw [abs_of_nonneg lo]
  linarith [pow_succ_le z0 z 1, pow_succ_le z0 z 3, pow_succ_le z0 z 5, pow_nonneg z0 3, pow_nonneg z0 5]
end Graupel.Proof.Head.Cov

namespace Graupel.Proof.Head
open Real Graupel.Proof.Head.Cov
theorem fall : Fall := by
  intro k hk
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have k1 : (k : ℝ) ≤ 1770 := by exact_mod_cast hk
  have e : angleOf k = 2 * π * k / 349707832321 := by rw [angleOf, show ((P4 : ℕ) : ℝ) = 349707832321 by norm_num [P4]]
  have t0 : 0 ≤ angleOf k := by rw [e]; positivity
  have t1 : 385727 * angleOf k ≤ 0.012268 := by rw [e]; nlinarith [pi_lt_d6, pi_pos]
  have t2 : 9.8696 * (k : ℝ) ^ 2 ≤ π ^ 2 * k ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith [pi_gt_d6]) (sq_nonneg _)
  have a := pow_le_pow_left₀ (abs_nonneg _) (psi_fall (x := 90000 * angleOf k) (by rw [abs_of_nonneg] <;> linarith)) 40
  have b := pow_le_pow_left₀ (abs_nonneg _) (psi_fall (x := 385727 * angleOf k) (by rw [abs_of_nonneg] <;> linarith)) 99
  have c := pow_le_one₀ (n := 40) (abs_nonneg _) (psi_abs (angleOf k))
  have d := pow_le_one₀ (n := 40) (abs_nonneg _) (psi_abs (300 * angleOf k))
  have n (x : ℝ) (m : ℕ) : 0 ≤ |unitTransform x| ^ m := pow_nonneg (abs_nonneg _) _
  simp only [smoothingTransform, abs_mul, abs_pow]
  calc _ ≤ 1 * 1 * exp (-(20342 / 5 * (90000 * angleOf k) ^ 2)) ^ 40 * exp (-(20342 / 5 * (385727 * angleOf k) ^ 2)) ^ 99 :=
      mul_le_mul (mul_le_mul (mul_le_mul c d (n ..) zero_le_one) a (n ..) (by norm_num)) b (n ..)
        (mul_nonneg (by norm_num) (pow_nonneg (exp_pos _).le _))
    _ ≤ _ := by
      rw [one_mul, one_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_le_exp, e]
      push_cast; linarith [sq_nonneg (k : ℝ)]
end Graupel.Proof.Head
