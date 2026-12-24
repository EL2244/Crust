import Common.LowBits.Proof.SignsPlan
/-! # The exponential moment of the low part of a uniform value -/
noncomputable section
namespace Common.LowBits
open Classical Finset
open scoped BigOperators

/-- The size of `r mod± 8192` for `r < 8192`. -/
def fold (r : ℕ) : ℕ := if r ≤ 4096 then r else 8192 - r
/-- `96 D^4` times a polynomial bound on `exp(j^2 / D)`, for `D = 4096^2`. -/
def weightNum (j : ℕ) : ℕ :=
  96 * 16777216 ^ 4 + 96 * 16777216 ^ 3 * j ^ 2 + 48 * 16777216 ^ 2 * j ^ 4 + 16 * 16777216 * j ^ 6 + 5 * j ^ 8
theorem sum_weightNum : 1000 * ∑ r ∈ range 8192, weightNum (fold r) ≤ 1463 * 8192 * (96 * 16777216 ^ 4) := by
  decide +kernel

/-- The weight of a coefficient with the low part `m`. -/
def lift (m : ℤ) : ℝ := Real.exp ((m : ℝ) ^ 2 / 16777216)
theorem lift_le_exp {m : ℤ} (h : |m| ≤ 4096) : lift m ≤ Real.exp 1 := by
  have : |(m : ℝ)| ≤ 4096 := by exact_mod_cast h
  refine Real.exp_le_exp.2 ((div_le_one (by norm_num)).2 ?_)
  nlinarith [sq_abs (m : ℝ), abs_nonneg (m : ℝ)]
theorem lift_le_weight {j : ℕ} (h : j ≤ 4096) :
    Real.exp ((j : ℝ) ^ 2 / 16777216) ≤ weightNum j / (96 * 16777216 ^ 4) := by
  have hj : (j : ℝ) ≤ 4096 := by exact_mod_cast h
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  refine (Real.exp_bound' (by positivity) ((div_le_one (by norm_num)).2 (by nlinarith)) (n := 4) (by norm_num)).trans_eq ?_
  simp only [sum_range_succ, sum_range_zero, Nat.factorial, weightNum]
  push_cast
  field_simp
  ring
theorem lift_modpm (n : ℕ) : lift (modpm n 8192) = Real.exp ((fold (n % 8192) : ℝ) ^ 2 / 16777216) := by
  have : (modpm n 8192) ^ 2 = (fold (n % 8192) : ℤ) ^ 2 := by
    rw [sq_eq_sq_iff_eq_or_eq_neg]
    unfold modpm fold
    split_ifs <;> omega
  rw [lift, show ((modpm n 8192 : ℤ) : ℝ) ^ 2 = (fold (n % 8192) : ℝ) ^ 2 by exact_mod_cast this]

theorem sum_periodic (f : ℕ → ℝ) (p k : ℕ) : ∑ n ∈ range (p * k), f (n % p) = k * ∑ r ∈ range p, f r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    exact sum_congr rfl fun r hr => by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 hr)]

theorem mean_lift : 𝔼 x : Fq, lift (modpm x.val 8192) ≤ 1.463 := by
  have one : ∑ r ∈ range 8192, Real.exp ((fold r : ℝ) ^ 2 / 16777216) ≤ 1.463 * 8192 := by
    refine (sum_le_sum fun r hr => lift_le_weight (j := fold r) ?_).trans ?_
    · have := mem_range.1 hr
      unfold fold
      split_ifs <;> omega
    · have : (1000 : ℝ) * ∑ r ∈ range 8192, (weightNum (fold r) : ℝ) ≤ 1463 * 8192 * (96 * 16777216 ^ 4) := by
        exact_mod_cast sum_weightNum
      rw [← sum_div, div_le_iff₀ (by positivity)]
      linarith
  have all : ∑ x : Fq, lift (modpm x.val 8192) = ∑ n ∈ range (8192 * 1023 + 1), lift (modpm n 8192) := by
    refine sum_nbij ZMod.val (fun x _ => mem_range.2 (ZMod.val_lt x)) (fun x _ y _ h => ZMod.val_injective q h)
      (fun n hn => ⟨(n : Fq), by simp, ZMod.val_cast_of_lt (mem_range.1 hn)⟩) fun _ _ => rfl
  rw [expect_eq_sum_div_card, card_univ, ZMod.card, all, sum_range_succ]
  simp only [lift_modpm]
  rw [sum_periodic fun r => Real.exp ((fold r : ℝ) ^ 2 / 16777216), div_le_iff₀ (by norm_num [q])]
  generalize ∑ r ∈ range 8192, Real.exp ((fold r : ℝ) ^ 2 / 16777216) = S at one
  norm_num [fold, q]
  linarith
end Common.LowBits
