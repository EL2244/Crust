import Ml87.Pingo.Proof.LiftSize.Program
/-! # The binomial series, the exponential and `κ` -/
noncomputable section
namespace Ml87.Pingo.Lift.Size
open Finset Real

theorem bin_eq (α : ℚ) : ∀ k, (bin α k : ℝ) = Ring.choose (α : ℝ) k
  | 0 => by simp [bin]
  | k + 1 => by
    rw [bin, Ring.choose_eq_smul, descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast, Nat.factorial_succ]
    push_cast
    rw [bin_eq α k, Ring.choose_eq_smul]
    simp only [smul_eq_mul, pow_one, pow_zero, nsmul_eq_mul, mul_one]
    field_simp
theorem series_near {α : ℚ} {x X : ℝ} (h : |x| ≤ X) (X1 : X ≤ 1 / 2) (α0 : 0 ≤ α) (αX : α * X ≤ 7) :
    |(1 + x) ^ (α : ℝ) - ∑ i ∈ range 14, (bin α i : ℝ) * x ^ i| ≤ 2 * |(bin α 14 : ℝ)| * X ^ 14 := by
  have X0 := (abs_nonneg x).trans h
  have s : HasSum (fun n => (bin α n : ℝ) * x ^ n) ((1 + x) ^ (α : ℝ)) := by
    have := (one_add_rpow_hasFPowerSeriesOnBall_zero (a := α)).hasSum (y := x) (by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ((norm_eq_abs x).trans_lt (by linarith)))
    simpa only [bin_eq, binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul, zero_add] using this
  have a0 : (0 : ℝ) ≤ α := by exact_mod_cast α0
  have step (n : ℕ) : |(bin α (n + 14) : ℝ)| * X ^ (n + 14) ≤ |(bin α 14 : ℝ)| * X ^ 14 * (1 / 2) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [add_right_comm, bin, pow_succ, pow_succ (1 / 2 : ℝ), ← mul_assoc _ _ (1 / 2 : ℝ)]
      push_cast
      rw [mul_div_assoc, abs_mul, mul_mul_mul_comm]
      refine mul_le_mul ih ?_ (by positivity) (by positivity)
      have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 14 + 1), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      rcases abs_cases ((α : ℝ) - (n + 14)) with c | c <;> rw [c.1] <;> nlinarith
  rw [← s.tsum_eq, ← s.summable.sum_add_tsum_nat_add 14, add_sub_cancel_left, ← Real.norm_eq_abs, mul_assoc, mul_comm 2]
  refine tsum_of_norm_bounded (hasSum_geometric_two.mul_left _) fun n => le_trans ?_ (step n)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h _) (norm_nonneg _)
theorem taylor_eq (z : ℚ) : ∀ n, (taylor z n : ℝ) = ∑ i ∈ range n, (z : ℝ) ^ i / i.factorial
  | 0 => by simp [taylor]
  | n + 1 => by rw [taylor, sum_range_succ, ← taylor_eq z n]; push_cast; rfl
theorem expLo_le {z : ℚ} (h : 0 ≤ z) : (expLo z : ℝ) ≤ exp z := by
  refine le_trans ?_ ((taylor_eq z 20).trans_le (sum_le_exp_of_nonneg (by exact_mod_cast h) 20))
  exact_mod_cast (div_le_iff₀ (by norm_num)).2 (Int.floor_le _)
theorem le_expHi {z : ℚ} (h : 0 ≤ z) (h1 : z ≤ 1) : exp z ≤ (expHi z : ℝ) := by
  refine (exp_bound' (n := 20) (by exact_mod_cast h) (by exact_mod_cast h1) (by norm_num)).trans ?_
  rw [← taylor_eq]
  have : taylor z 20 + z ^ 20 * 21 / (Nat.factorial 20 * 20) ≤ expHi z := (le_div_iff₀ (by norm_num)).2 (Int.le_ceil _)
  have := (Rat.cast_le (K := ℝ)).2 this
  push_cast at this ⊢
  convert this using 3; norm_num
theorem Close.near {a k : ℚ} (h : Close a k) : |exp (-2 * π ^ 2 * (a / 5) ^ 2) - k| ≤ eta := by
  obtain ⟨-, z0, z1, k0, -, up, down⟩ := h
  have p1 := pi_gt_d20; have p2 := pi_lt_d20
  have lo : (zLo a : ℝ) ≤ π ^ 2 * a ^ 2 / 200 := by
    have : zLo a ≤ 3.14159265358979323846 ^ 2 * a ^ 2 / 200 := (div_le_iff₀ (by norm_num)).2 (Int.floor_le _)
    have := (Rat.cast_le (K := ℝ)).2 this
    push_cast at this
    exact this.trans (by gcongr)
  have hi : π ^ 2 * a ^ 2 / 200 ≤ (zHi a : ℝ) := by
    have : 3.14159265358979323847 ^ 2 * a ^ 2 / 200 ≤ zHi a := (le_div_iff₀ (by norm_num)).2 (Int.le_ceil _)
    have := (Rat.cast_le (K := ℝ)).2 this
    push_cast at this
    exact le_trans (by gcongr) this
  have e : exp (-2 * π ^ 2 * (a / 5) ^ 2) = (exp (π ^ 2 * a ^ 2 / 200) ^ 16)⁻¹ := by
    rw [← exp_nat_mul, ← exp_neg]; congr 1; push_cast; ring
  have z2 : 0 ≤ zHi a := by exact_mod_cast ((Rat.cast_nonneg.2 z0).trans (lo.trans hi) : (0 : ℝ) ≤ zHi a)
  have l0 : (0 : ℝ) ≤ expLo (zLo a) := by
    have : (0 : ℝ) ≤ taylor (zLo a) 20 := (taylor_eq ..).symm ▸ sum_nonneg fun i _ => by have : (0 : ℝ) ≤ zLo a := Rat.cast_nonneg.2 z0; positivity
    have t : 0 ≤ taylor (zLo a) 20 * 10 ^ 30 := mul_nonneg (by exact_mod_cast this) (by norm_num)
    exact Rat.cast_nonneg.2 (div_nonneg (Int.cast_nonneg (Int.floor_nonneg.2 t)) (by norm_num))
  have a1 := pow_le_pow_left₀ l0 ((expLo_le z0).trans (exp_le_exp.2 lo)) 16
  have a2 := pow_le_pow_left₀ (exp_pos _).le ((exp_le_exp.2 hi).trans (le_expHi z2 z1)) 16
  have up := (Rat.cast_le (K := ℝ)).2 up; have down := (Rat.cast_le (K := ℝ)).2 down; have k0 := (Rat.cast_le (K := ℝ)).2 k0
  have η : (0 : ℝ) < eta := by norm_num [eta]
  push_cast at up down
  rw [e]
  have y0 : 0 < exp (π ^ 2 * a ^ 2 / 200) ^ 16 := by positivity
  generalize exp (π ^ 2 * a ^ 2 / 200) ^ 16 = y at *
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, ← one_div, le_div_iff₀ y0, div_le_iff₀ y0]
  constructor <;> nlinarith
end Ml87.Pingo.Lift.Size
