import Ml87.Glaze.Centred.Statement.List
import Mathlib.Analysis.Complex.ExponentialBounds
-- A copy of `Glaze.Centred.Proof.Check.Meet` at the constants of ML-DSA-87.
/-! # Conditions on the rows -/
noncomputable section
namespace Glaze.Game.Centred
open Common Finset Real

theorem exp_step (n : ℕ) : (1001000500166 / 10 ^ 12 : ℝ) ^ n ≤ exp (n / 1000) ∧ exp (n / 1000) ≤ (1001000500167 / 10 ^ 12 : ℝ) ^ n := by
  have a := abs_le.1 (exp_bound (x := 1 / 1000) (by norm_num [abs_of_pos]) (n := 4) (by norm_num))
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at a
  norm_num [abs_of_pos] at a
  rw [show (n / 1000 : ℝ) = n * (1 / 1000) by ring, exp_nat_mul]
  constructor <;> refine pow_le_pow_left₀ (by positivity) ?_ n <;> norm_num <;> linarith [a.1, a.2]
theorem window_near : 0.9698026 ≤ 1 - exp (-3.5) ∧ 1 - exp (-3.5) ≤ 0.9698027 := by
  have n : (10 ^ 12) ^ 3500 * 10 ^ 7 ≤ 301974 * 1001000500166 ^ 3500 ∧ 301973 * 1001000500167 ^ 3500 ≤ (10 ^ 12) ^ 3500 * 10 ^ 7 := by decide +kernel
  obtain ⟨a, b⟩ := exp_step 3500
  have n1 : ((10 ^ 12) ^ 3500 * 10 ^ 7 : ℝ) ≤ 301974 * 1001000500166 ^ 3500 := by exact_mod_cast n.1
  have n2 : (301973 * 1001000500167 ^ 3500 : ℝ) ≤ (10 ^ 12) ^ 3500 * 10 ^ 7 := by exact_mod_cast n.2
  clear n
  rw [div_pow, div_le_iff₀ (by positivity)] at a
  rw [div_pow, le_div_iff₀ (by positivity)] at b
  have p : (0 : ℝ) < (10 ^ 12) ^ 3500 := by positivity
  rw [show ((3500 : ℕ) / 1000 : ℝ) = 3.5 by norm_num] at a b
  generalize ((10 : ℝ) ^ 12) ^ 3500 = P at *
  generalize (1001000500166 : ℝ) ^ 3500 = A at *
  generalize (1001000500167 : ℝ) ^ 3500 = B at *
  have e := exp_pos 3.5
  have c : 10 ^ 7 ≤ 301974 * exp 3.5 := le_of_mul_le_mul_left (by nlinarith) p
  have d : 301973 * exp 3.5 ≤ 10 ^ 7 := le_of_mul_le_mul_left (by nlinarith) p
  have i : exp (-3.5) * exp 3.5 = 1 := by rw [← exp_add]; norm_num
  have f := exp_pos (-3.5)
  constructor <;> nlinarith
theorem blocks {ρ : Row} (h : ρ ∈ rows) (c : ρ.Centred) : ρ.K = round (exp (ρ.level / 1000) / (1 - exp (-3.5))) := by
  have n : ∀ ρ ∈ rows, ρ.dev₀ ≠ 0 → 2 * ρ.K * 9698027 * (10 ^ 12) ^ ρ.level ≤ 2 * 10 ^ 7 * 1001000500166 ^ ρ.level + 9698027 * (10 ^ 12) ^ ρ.level ∧ 1 ≤ ρ.K ∧
      2 * 10 ^ 7 * 1001000500167 ^ ρ.level < (2 * ρ.K + 1) * 9698026 * (10 ^ 12) ^ ρ.level := by decide +kernel
  obtain ⟨n1, k, n2⟩ := n ρ h c
  obtain ⟨a, b⟩ := exp_step ρ.level
  obtain ⟨w1, w2⟩ := window_near
  have n1 : (2 * ρ.K * 9698027 * (10 ^ 12) ^ ρ.level : ℝ) ≤ 2 * 10 ^ 7 * 1001000500166 ^ ρ.level + 9698027 * (10 ^ 12) ^ ρ.level := by exact_mod_cast n1
  have n2 : (2 * 10 ^ 7 * 1001000500167 ^ ρ.level : ℝ) < (2 * ρ.K + 1) * 9698026 * (10 ^ 12) ^ ρ.level := by exact_mod_cast n2
  have k : (1 : ℝ) ≤ ρ.K := by exact_mod_cast k
  rw [div_pow, div_le_iff₀ (by positivity)] at a
  rw [div_pow, le_div_iff₀ (by positivity)] at b
  have p : (0 : ℝ) < (10 ^ 12) ^ ρ.level := by positivity
  generalize ((10 : ℝ) ^ 12) ^ ρ.level = P at *
  generalize exp (ρ.level / 1000) = E at *
  have c : (2 * ρ.K - 1) * 9698027 ≤ 2 * 10 ^ 7 * E := le_of_mul_le_mul_left (by nlinarith) p
  have d : 2 * 10 ^ 7 * E < (2 * ρ.K + 1) * 9698026 := lt_of_mul_lt_mul_left (by nlinarith) p.le
  generalize 1 - exp (-3.5) = W at *
  symm
  rw [round_eq, Int.floor_eq_iff, ← sub_le_iff_le_add, ← lt_sub_iff_add_lt, le_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
  push_cast
  constructor <;> nlinarith
theorem rowsMeet : RowsMeet := fun ρ h => by
  have n : ∀ ρ ∈ rows, (0 < ρ.T' ∧ 0 < ρ.bt ∧ ρ.bt ≤ 1570) ∧ let v (d : ℕ) : ℤ := 12 * d ^ 2 - ρ.T' * ρ.cell ^ 2; let d₀ := if ρ.dev₀ = 0 then ρ.dev₂ else ρ.dev₀
      0 ≤ v ρ.dev₂ ∧ v ρ.dev₂ ≤ v d₀ ∧ v d₀ ≤ 12 * ρ.dev₁ ^ 2 ∧ 100 * (12 * ρ.dev₁ ^ 2 - 3072 * ρ.T') ≤ 3844 * (v ρ.dev₂ - 3072 * ρ.T') := by decide +kernel
  obtain ⟨⟨t, b0, b1⟩, v0, v1, v2, v3⟩ := n ρ h
  have l := log_two_gt_d9
  have m : (702 * ρ.bt : ℝ) ≤ 100000 * ρ.m₀ := by exact_mod_cast show 702 * ρ.bt ≤ 100000 * ρ.m₀ by unfold Row.m₀; omega
  have b0 : (0 : ℝ) < ρ.bt := by exact_mod_cast b0
  have b1 : (ρ.bt : ℝ) ≤ 1570 := by exact_mod_cast b1
  have t : (0 : ℝ) < ρ.T' := by exact_mod_cast t
  have y : 0 < ρ.m₀ * log 2 := by nlinarith
  have s : 0 < ρ.scale := div_pos (by norm_num) y
  have f : (ρ.b : ℝ) ≤ ρ.scale * ρ.bt / 10000 := Int.floor_le _
  simp only at v0 v1 v2 v3
  generalize hd : (if ρ.dev₀ = 0 then ρ.dev₂ else ρ.dev₀) = d₀ at v1 v2
  have v0 : (0 : ℝ) ≤ 12 * ρ.dev₂ ^ 2 - ρ.T' * ρ.cell ^ 2 := by exact_mod_cast v0
  have v1 : (12 * ρ.dev₂ ^ 2 - ρ.T' * ρ.cell ^ 2 : ℝ) ≤ 12 * d₀ ^ 2 - ρ.T' * ρ.cell ^ 2 := by exact_mod_cast v1
  have v2 : (12 * d₀ ^ 2 - ρ.T' * ρ.cell ^ 2 : ℝ) ≤ 12 * ρ.dev₁ ^ 2 := by exact_mod_cast v2
  have v3 : (100 * (12 * ρ.dev₁ ^ 2 - 3072 * ρ.T') : ℝ) ≤ 3844 * (12 * ρ.dev₂ ^ 2 - ρ.T' * ρ.cell ^ 2 - 3072 * ρ.T') := by exact_mod_cast v3
  have e1 : ρ.dev.1 ^ 2 = 12 * ρ.dev₁ ^ 2 / (12 * ρ.T') := by rw [Row.dev, sq_sqrt (by positivity)]; field_simp
  have e2 : ρ.dev.2 ^ 2 = (12 * ρ.dev₂ ^ 2 - ρ.T' * ρ.cell ^ 2) / (12 * ρ.T') := sq_sqrt (by positivity)
  have e0 : ρ.devZero ^ 2 = (12 * d₀ ^ 2 - ρ.T' * ρ.cell ^ 2) / (12 * ρ.T') := by
    rw [Row.devZero, hd]; exact sq_sqrt (div_nonneg (v0.trans v1) (by positivity))
  refine ⟨?_, ?_, sqrt_le_sqrt ?_, sqrt_le_sqrt ?_, ?_, blocks h⟩
  · rw [Row.B, div_le_iff₀ s]; nlinarith
  · have : ρ.scale * ρ.bt / 10000 < 2 ^ 16 := by
      rw [Row.scale, div_mul_eq_mul_div, div_div, div_lt_iff₀ (by positivity)]; nlinarith
    exact_mod_cast f.trans_lt this
  · rw [e2, e0]; gcongr
  · rw [e0, e1]; gcongr
  · show √(ρ.dev.1 ^ 2 - 16 ^ 2) ≤ 6.2 * √(ρ.dev.2 ^ 2 - 16 ^ 2)
    rw [← sqrt_sq (show (0 : ℝ) ≤ 6.2 by norm_num), ← sqrt_mul (by positivity), e1, e2]
    refine sqrt_le_sqrt ?_
    rw [div_sub' (by positivity), div_sub' (by positivity), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end Glaze.Game.Centred
