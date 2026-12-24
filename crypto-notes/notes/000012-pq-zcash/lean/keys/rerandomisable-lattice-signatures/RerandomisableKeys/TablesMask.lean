import RerandomisableKeys.TablesLine
import RerandomisableKeys.TablesSum
/-! One coefficient of the mask: the weights lie above a multiple of the Gaussian, their sums, the Gaussian's mass and tails. -/
namespace EitherOrderSigning.ManyMessageSet.Tables
open Real Finset
theorem exp_pow (k n : ℕ) (n0 : n ≠ 0) : exp (-(log 2 * k / n)) ^ n * 2 ^ k = 1 := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast n0
  rw [← exp_nat_mul, ← exp_log (show (0 : ℝ) < 2 ^ k by positivity), ← exp_add, log_pow, exp_eq_one_iff]; field_simp; ring
theorem root_le {a b k n : ℕ} (n0 : n ≠ 0) (h : a ^ n ≤ b ^ n * 2 ^ k) : a * exp (-(log 2 * k / n)) ≤ b := by
  refine le_of_pow_le_pow_left₀ n0 (Nat.cast_nonneg b) ?_
  have h : (a : ℝ) ^ n ≤ b ^ n * 2 ^ k := by exact_mod_cast h
  rw [mul_pow]; refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  rw [mul_assoc, mul_comm (2 ^ k), exp_pow k n n0, mul_one]
theorem le_root {a b k n : ℕ} (n0 : n ≠ 0) (h : b ^ n * 2 ^ k ≤ a ^ n) : b ≤ a * exp (-(log 2 * k / n)) := by
  refine le_of_pow_le_pow_left₀ n0 (by positivity) (le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2 ^ k by positivity))
  rw [mul_pow, mul_assoc, exp_pow k n n0, mul_one]; exact_mod_cast h
/-- rho(y) = exp(-c0 |y0|^2 - c1 |(y1, y2)|^2) -/
noncomputable def c0 : ℝ := log 2 / 4
noncomputable def c1 : ℝ := 5 * log 2 / 2 ^ 30
def μ0 : ℕ := 1008713068
def μ1 : ℕ := 2 ^ 18 * 1786460872
def tot1 : ℕ := 14610454009394509222
theorem sq_natAbs (j : ℤ) : (j : ℝ) ^ 2 = (j.natAbs ^ 2 : ℕ) := by simp [Nat.cast_natAbs]
theorem wt0_zero {j : ℤ} (h : j ∉ Icc (-32) 31) : wt0 j = 0 := if_neg (mem_Icc.not.1 h)
theorem wt0_ge {j : ℤ} (h : j ∈ Icc (-32) 31) : μ0 * exp (-c0 * j ^ 2) ≤ wt0 j := by
  have : ∀ j ∈ Icc (-32 : ℤ) 31, μ0 ^ 4 ≤ wt0 j ^ 4 * 2 ^ j.natAbs ^ 2 := by decide +kernel
  refine le_of_eq_of_le ?_ (root_le four_ne_zero (this j h))
  rw [sq_natAbs, c0]; congr 2; push_cast; ring
theorem wt0_sum : ∑ j ∈ Icc (-32) 31, wt0 j = 2 ^ 32 := by decide +kernel
theorem wt1_zero {j : ℤ} (h : 2 ^ 18 ≤ j.natAbs) : wt1 j = 0 := by rw [wt1, cellWt, mx, if_neg (by omega), zero_mul]
theorem wt1_ge {j : ℤ} (h : j.natAbs < 2 ^ 18) : μ1 * exp (-c1 * j ^ 2) ≤ wt1 j := by
  rw [sq_natAbs, wt1, cellWt]
  have d := Nat.div_add_mod j.natAbs (2 ^ 13)
  have v1 := Nat.mod_lt j.natAbs (show 0 < 2 ^ 13 by norm_num)
  have x1 : j.natAbs / 2 ^ 13 < 32 := by omega
  generalize j.natAbs / 2 ^ 13 = x at *; generalize j.natAbs % 2 ^ 13 = v at *; rw [← d]
  have m : ∀ x < 32, 1786460872 ^ 16 ≤ mx x ^ 16 * 2 ^ (5 * x ^ 2) := by decide +kernel
  have m := root_le (by norm_num) (m x x1)
  have e := abs_le.1 (ex2_near (e := 5 * v * (v + 2 ^ 14 * x) / 2 ^ 4) (Nat.div_lt_of_lt_mul (by nlinarith)))
  have f : ((5 * v * (v + 2 ^ 14 * x) / 2 ^ 4 : ℕ) : ℝ) ≤ 5 * v * (v + 2 ^ 14 * x) / 2 ^ 4 := Nat.cast_div_le.trans_eq (by push_cast; ring)
  have l := ln2.1
  have n : 2 ^ 18 * exp (-(c1 * (v * (v + 2 ^ 14 * x)))) ≤ nxv x v := by
    unfold nxv; rw [Nat.cast_min]; refine le_min ?_ ?_
    · generalize 5 * v * (v + 2 ^ 14 * x) / 2 ^ 4 = e' at *
      have : exp (-(c1 * (v * (v + 2 ^ 14 * x)))) ≤ exp (-(log 2 * e' / 2 ^ 26)) := exp_le_exp.2 (by unfold c1; nlinarith)
      have b : (ex2 e' : ℝ) < (ex2 e' / 2 ^ 13 : ℕ) * 2 ^ 13 + 2 ^ 13 := by exact_mod_cast Nat.lt_div_mul_add (by norm_num)
      rw [Nat.cast_add (ex2 e' / 2 ^ 13), Nat.cast_two]; linarith [e.1]
    · have : exp (-(c1 * (v * (v + 2 ^ 14 * x)))) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (by unfold c1; positivity))
      push_cast; linarith
  refine le_of_eq_of_le ?_ ((mul_le_mul m n (by positivity) (Nat.cast_nonneg _)).trans_eq (Nat.cast_mul ..).symm)
  rw [mul_mul_mul_comm, ← exp_add, μ1, c1]; push_cast; congr 1; · norm_num
  congr 1; ring
theorem wt1_sum : ∑ j ∈ Ioo (-2 ^ 18) (2 ^ 18), wt1 j = tot1 := by
  have z : cellWt 0 = 1786460909 * 2 ^ 18 := by decide +kernel
  have : ∀ n : ℕ, ∑ j ∈ Ioo (-(n + 1 : ℤ)) (n + 1), wt1 j + cellWt 0 = 2 * ∑ i ∈ range (n + 1), cellWt i := fun n => by
    induction n with
    | zero => rw [show Ioo (-((0 : ℕ) + 1 : ℤ)) ((0 : ℕ) + 1) = {0} by decide]; simp [wt1, two_mul]
    | succ n ih =>
      rw [show Ioo (-((n + 1 : ℕ) + 1 : ℤ)) ((n + 1 : ℕ) + 1) = insert (n + 1 : ℤ) (insert (-(n + 1 : ℤ)) (Ioo (-(n + 1 : ℤ)) (n + 1))) by
        ext; simp; omega, sum_insert (by simp; omega), sum_insert (by simp), sum_range_succ _ (n + 1)]
      have : wt1 (n + 1) = cellWt (n + 1) ∧ wt1 (-(n + 1)) = cellWt (n + 1) := ⟨rfl, rfl⟩
      omega
  have := this (2 ^ 18 - 1)
  rw [show ((2 ^ 18 - 1 : ℕ) + 1 : ℤ) = 2 ^ 18 by norm_num, show 2 ^ 18 - 1 + 1 = 2 ^ 18 by norm_num, cell_sum, z] at this
  exact Nat.add_right_cancel (this.trans (by norm_num [tot1]))
/-- the mass of a one-dimensional Gaussian -/
noncomputable def mass (c : ℝ) : ℝ := ∑' j : ℤ, exp (-c * j ^ 2)
theorem mass_near {c lo hi : ℝ} (h : 0 < c) (h1 : c ≤ 0.3) (l0 : 0 ≤ lo) (l : lo ^ 2 * c ≤ π) (u : π ≤ hi ^ 2 * c) (h0 : 0 ≤ hi) :
    lo * (1 - 3e-11) ≤ mass c ∧ mass c ≤ hi * (1 + 3e-11) := by
  have k := abs_le.1 (poisson_abs h 0); have p1 := pi_gt_d2
  have t := theta_le (c := π ^ 2 / c) (by positivity) ((exp_le_exp.2 (neg_le_neg ((le_div_iff₀ h).2 (by nlinarith)))).trans exp25) (by norm_num)
  have a : lo ≤ √(π / c) := le_sqrt_of_sq_le ((le_div_iff₀ h).2 l)
  have b : √(π / c) ≤ hi := sqrt_le_iff.2 ⟨h0, (div_le_iff₀ h).2 u⟩
  have t := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 (t.trans (show _ ≤ 1 + 3e-11 by norm_num))) (sqrt_nonneg (π / c))
  simp only [add_zero] at k; unfold mass
  constructor <;> linarith [k.1, k.2]
theorem mass0 : 1 ≤ mass c0 ∧ μ0 * mass c0 ≤ 2 ^ 32 := by
  have l := ln2; have := pi_gt_d20; have := pi_lt_d20
  have := mass_near (c := c0) (lo := 4) (hi := 4.25786808) (by unfold c0; linarith) (by unfold c0; linarith) (by norm_num) (by unfold c0; linarith)
    (by unfold c0; linarith) (by norm_num)
  unfold μ0; constructor <;> norm_num at * <;> linarith
theorem mass1 : 31198.02764 ≤ mass c1 ∧ μ1 * mass c1 ≤ tot1 := by
  have l := ln2; have := pi_gt_d20; have := pi_lt_d20
  have := mass_near (c := c1) (lo := 31198.0276428) (hi := 31198.03) (by unfold c1; linarith) (by unfold c1; linarith) (by norm_num) (by unfold c1; linarith)
    (by unfold c1; linarith) (by norm_num)
  unfold μ1 tot1; constructor <;> norm_num at * <;> linarith
theorem tail_le {c q : ℝ} (h : 0 < c) (T k : ℕ) (hk : k * log 2 ≤ 3 / 4 * c * T ^ 2) (hq : exp (-(c / 4)) ≤ q) (q1 : q < 1) (S : ℤ → Prop) [DecidablePred S]
    (hS : ∀ j, S j → T ≤ j.natAbs) : ∑' j : ℤ, (if S j then exp (-c * j ^ 2) else 0) ≤ (1 + 2 * (q / (1 - q ^ 3))) / 2 ^ k := by
  have s := (sm0 (c := c / 4) (by positivity)).div_const (2 ^ k)
  have b : ∀ j : ℤ, (if S j then exp (-c * j ^ 2) else 0) ≤ exp (-(c / 4) * j ^ 2) / 2 ^ k := fun j => by
    split_ifs with m; swap; · positivity
    have : (T : ℝ) ^ 2 ≤ j ^ 2 := by rw [sq_natAbs]; exact_mod_cast Nat.pow_le_pow_left (hS j m) 2
    rw [← exp_log (show (0 : ℝ) < 2 ^ k by positivity), ← exp_sub, log_pow, exp_le_exp]; nlinarith
  refine (Summable.tsum_le_tsum b (.of_nonneg_of_le (fun j => by positivity) b s) s).trans ?_
  rw [tsum_div_const]; exact div_le_div_of_nonneg_right (theta_le (by positivity) hq q1) (by positivity)
theorem tail0 : ∑' j : ℤ, (if wt0 j = 0 then exp (-c0 * j ^ 2) else 0) ≤ 1 / 2 ^ 187 := by
  have l := ln2
  refine (tail_le (q := 0.96) (by unfold c0; linarith) 32 192 (by unfold c0; norm_num; linarith) ((exp_le_exp.2 (by unfold c0; linarith)).trans
    (exp_neg_bound (x := 0.043) (by norm_num) 2 (by norm_num) (by norm_num [sum_range_succ]))) (by norm_num) _ fun j z => ?_).trans (by norm_num)
  by_contra c
  have := wt0_ge (j := j) (mem_Icc.2 (by omega)); rw [z] at this
  exact absurd this (not_le.2 (by rw [Nat.cast_zero]; unfold μ0; positivity))
theorem tail1 : ∑' j : ℤ, (if wt1 j = 0 then exp (-c1 * j ^ 2) else 0) ≤ 1 / 2 ^ 200 := by
  have l := ln2
  refine (tail_le (q := 1 - 1 / 2 ^ 32) (by unfold c1; linarith) (2 ^ 18) 240 (by unfold c1; norm_num; linarith) ((exp_le_exp.2 (by unfold c1; linarith)).trans
    (exp_neg_bound (x := 1 / 2 ^ 31) (by norm_num) 2 (by norm_num) (by norm_num [sum_range_succ]))) (by norm_num) _ fun j z => ?_).trans (by norm_num)
  by_contra c
  have := wt1_ge (j := j) (by omega); rw [z] at this
  exact absurd this (not_le.2 (by rw [Nat.cast_zero]; unfold μ1; positivity))
def lo (j : ℤ) : ℕ := [1099511627776, 924575386326, 549755813888, 231143846581, 68719476736, 14446490411, 2147483648, 225726412, 16777216].getD j.natAbs 0
/-- the Gaussian mass of J -/
theorem massJ : 4681556852996 / 2 ^ 40 ≤ ∑ j ∈ Icc (-8 : ℤ) 7, exp (-c0 * j ^ 2) := by
  have a : ∀ j ∈ Icc (-8 : ℤ) 7, lo j ^ 4 * 2 ^ j.natAbs ^ 2 ≤ (2 ^ 40) ^ 4 := by decide +kernel
  have b : ∑ j ∈ Icc (-8 : ℤ) 7, lo j = 4681556852996 := by decide +kernel
  rw [div_le_iff₀' (by positivity), mul_sum]
  refine le_of_eq_of_le (b := ∑ j ∈ Icc (-8 : ℤ) 7, (lo j : ℝ)) (by rw [← Nat.cast_sum, b, Nat.cast_ofNat])
    (sum_le_sum fun j m => (le_root four_ne_zero (a j m)).trans_eq ?_)
  rw [sq_natAbs, c0]; push_cast; congr 1; · norm_num
  congr 1; ring
/-- the constant of the exact test keeps w ≤ W0, and gives 1 / p0 ≤ 2.7474 -/
theorem const_bounds : testConst * ((10 ^ 8 + 305) * 2 ^ 31) ^ 256 * 2 ^ 168 ≤ μ1 ^ 4096 * μ0 ^ 256 * (10 ^ 8 * 4278571057) ^ 256 * (2 ^ 168 - 1) ∧
    10 ^ 4 * (2 ^ 40 * 2 ^ 33) ^ 256 * (10 ^ 5 * tot1) ^ 4096 ≤ 27474 * 4681556852996 ^ 256 * testConst * 3119802764 ^ 4096 := by decide +kernel
end EitherOrderSigning.ManyMessageSet.Tables
#print axioms EitherOrderSigning.ManyMessageSet.Tables.wt1_ge
#print axioms EitherOrderSigning.ManyMessageSet.Tables.wt1_sum
#print axioms EitherOrderSigning.ManyMessageSet.Tables.const_bounds
