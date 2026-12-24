import Ml87.Glaze.Common.Smoothing.Proof.Ideal
import Ml87.Glaze.Common.Smoothing.Proof.Rows
-- A copy of `Common.Smoothing.Proof.Sound`, cut to what is used here, with no constant changed.
/-! # Bounds used to check the certificate -/
namespace Common.Smoothing
open Real Finset Matrix

theorem eps_le_1000 {u : ℝ} (hu : 60 ≤ u) : eps u ≤ 1 / 2 ^ 1000 := by
  have hu0 : 0 < u := by linarith
  refine (eps_le hu0).trans ?_
  set x := Real.exp (-(2 * π ^ 2 * u)) with hx
  have hπ : 3.14 < π := Real.pi_gt_d2
  have h1 : ((1002 : ℕ) : ℝ) ≤ 2 * π ^ 2 * u := by push_cast; nlinarith
  have he : (2 : ℝ) ≤ Real.exp 1 := (lt_trans (by norm_num) Real.exp_one_gt_d9).le
  have hq1 : x ≤ 1 / 2 ^ 1002 := by
    calc x ≤ Real.exp (-((1002 : ℕ) : ℝ)) := Real.exp_le_exp.2 (by linarith)
      _ = 1 / Real.exp 1 ^ 1002 := by
        rw [← Real.exp_nat_mul, Real.exp_neg, mul_one, one_div]
      _ ≤ 1 / (2 : ℝ) ^ 1002 := by gcongr
  have hq0 : 0 ≤ x := (Real.exp_pos _).le
  have h4 : (1 : ℝ) / 2 ^ 1000 = 4 * (1 / 2 ^ 1002) := by
    rw [show (1002 : ℕ) = 1000 + 2 from rfl, pow_add]
    generalize hy : (2 : ℝ) ^ 1000 = y
    have : 0 < y := hy ▸ by positivity
    field_simp; norm_num
  have h5 : (1 : ℝ) / 2 ^ 1002 ≤ 1 / 2 ^ 1 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  rw [h4]
  generalize (1 : ℝ) / 2 ^ 1002 = y at *
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem pow_W : (1 + 1 / 2 ^ 1000 : ℚ) ^ 256 ≤ Wq := by decide +kernel

theorem theta_le_P {U P0 : ℚ} (h10 : 10 ≤ U) (hP : 0 ≤ P0)
    (h : 2 * (3141593 / 1000000) * U ≤ P0 ^ 2) :
    theta U 0 ≤ ((P0 * (1 + 1 / 1000000000) : ℚ) : ℝ) := by
  have h10' : (10 : ℝ) ≤ U := by exact_mod_cast h10
  have hP' : (0 : ℝ) ≤ P0 := by exact_mod_cast hP
  have h' : 2 * (3141593 / 1000000 : ℝ) * U ≤ (P0 : ℝ) ^ 2 := by
    have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this
  have hπ : π < 3.141593 := Real.pi_lt_d6
  have hs : √(2 * π * U) ≤ P0 := Real.sqrt_le_iff.2 ⟨hP', by nlinarith⟩
  have he : eps U ≤ 1 / 1000000000 := by
    refine (eps_le_of_ten_le h10').trans ?_
    refine le_trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (show 30 ≤ 280 by norm_num))) (by norm_num)
  have h0 := eps_nonneg (U : ℝ)
  refine (theta_le (by linarith) 0).trans ?_
  push_cast
  gcongr

theorem expLB_le (n : ℕ) {f : ℚ} (hf : 0 ≤ f) : (expLB n f : ℝ) ≤ exp (n + f) := by
  have hf' : (0 : ℝ) ≤ f := by exact_mod_cast hf
  have h1 := Real.sum_le_exp_of_nonneg hf' 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
  have he : (27182818283 / 10000000000 : ℝ) ≤ exp 1 := (lt_of_le_of_lt (by norm_num) Real.exp_one_gt_d9).le
  rw [exp_add, show exp (n : ℝ) = exp 1 ^ n by rw [← Real.exp_nat_mul, mul_one]]
  unfold expLB
  push_cast
  refine mul_le_mul (pow_le_pow_left₀ (by norm_num) he n) ?_ (by positivity) (by positivity)
  norm_num at h1
  linarith

theorem expLB_pos (n : ℕ) {f : ℚ} (hf : 0 ≤ f) : 0 < expLB n f := by
  unfold expLB; positivity

theorem sum_map_range (g : ℕ → ℚ) (n : ℕ) : ((List.range n).map g).sum = ∑ j ∈ range n, g j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem dualVar_le {v : ℝ} {U : ℚ} (hv : 0 < v) (hU : 0 ≤ U)
    (h : (70231389093889 : ℝ) ≤ U * (4 * 3.141592 ^ 2 * v)) : dualVar v ≤ U := by
  have hπ : 3.141592 < π := Real.pi_gt_d6
  have hU' : (0 : ℝ) ≤ U := by exact_mod_cast hU
  unfold dualVar
  rw [div_le_iff₀ (by positivity), show ((q : ℕ) : ℝ) ^ 2 = 70231389093889 by norm_num [q]]
  refine h.trans ?_
  gcongr

end Common.Smoothing
