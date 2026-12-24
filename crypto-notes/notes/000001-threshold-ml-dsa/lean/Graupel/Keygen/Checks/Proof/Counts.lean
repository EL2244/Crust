import Graupel.Keygen.Checks.Statement
/-! # The counts of claims and their chances at the real primes -/
noncomputable section
namespace Graupel.Keygen.Checks
open Common
open scoped ENNReal

/-- A bound (a/p)^c ≤ 2^(-n/100) follows from a^(100 c) 2^n ≤ p^(100 c). -/
theorem pow_le_two_rpow {a p c n : ℕ} (hp : 0 < p) (h : (a ^ c) ^ 100 * 2 ^ n ≤ (p ^ c) ^ 100) :
    ((a : ℝ≥0∞) / p) ^ c ≤ 2 ^ (-((n : ℝ) / 100)) := by
  have hr : ((a : ℝ) / p) ^ c ≤ 2 ^ (-((n : ℝ) / 100)) := by
    refine le_of_pow_le_pow_left₀ (n := 100) (by norm_num) (by positivity) ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((n : ℝ) / 100))), ← Real.rpow_mul (by norm_num),
      show -((n : ℝ) / 100) * ((100 : ℕ) : ℝ) = -(n : ℝ) by push_cast; ring, Real.rpow_neg (by norm_num),
      Real.rpow_natCast, div_pow, div_pow, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact_mod_cast h
  have e1 : ((a : ℝ≥0∞) / p) ^ c = ENNReal.ofReal (((a : ℝ) / p) ^ c) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by exact_mod_cast hp)]; simp
  have e2 : (2 : ℝ≥0∞) ^ (-((n : ℝ) / 100)) = ENNReal.ofReal (2 ^ (-((n : ℝ) / 100))) := by
    rw [← ENNReal.ofReal_rpow_of_pos (by norm_num)]; simp
  rw [e1, e2]; exact ENNReal.ofReal_le_ofReal hr

/-- No number from lo to lo + 2^n - 1, other than 0 and 1, divides p. -/
def clear (p : ℕ) : ℕ → ℕ → Bool
  | 0, lo => lo < 2 || p % lo != 0
  | n + 1, lo => clear p n lo && clear p n (lo + 2 ^ n)

theorem clear_spec (p : ℕ) : ∀ n lo, clear p n lo = true → ∀ d, lo ≤ d → d < lo + 2 ^ n → 2 ≤ d → ¬ d ∣ p
  | 0, lo, h, d, h1, h2, h3 => by
    obtain rfl : d = lo := by omega
    simp only [clear, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    intro hd
    rcases h with h | h
    · omega
    · exact h (Nat.mod_eq_zero_of_dvd hd)
  | n + 1, lo, h, d, h1, h2, h3 => by
    simp only [clear, Bool.and_eq_true] at h
    rcases lt_or_ge d (lo + 2 ^ n) with hd | hd
    · exact clear_spec p n lo h.1 d h1 hd h3
    · exact clear_spec p n _ h.2 d hd (by rw [pow_succ] at h2; omega) h3

theorem clear_0 : clear 232798721 15 0 = true := by decide +kernel
theorem clear_1 : clear 234572801 15 0 = true := by decide +kernel
theorem clear_2 : clear 232207361 15 0 = true := by decide +kernel
theorem clear_3 : clear 231024641 15 0 = true := by decide +kernel
theorem clear_4 : clear 236346881 15 0 = true := by decide +kernel
theorem clear_5 : clear 236938241 15 0 = true := by decide +kernel
theorem clear_6 : clear 230039041 15 0 = true := by decide +kernel
theorem clear_7 : clear 378470401 15 0 = true := by decide +kernel
theorem clear_8 : clear 378273281 15 0 = true := by decide +kernel
theorem clear_9 : clear 1001566721 15 0 = true := by decide +kernel
theorem clear_10 : clear 268477441 15 0 = true := by decide +kernel
theorem clear_11 : clear 269660161 15 0 = true := by decide +kernel
theorem clear_12 : clear 1002355201 15 0 = true := by decide +kernel
theorem clear_13 : clear 95208961 15 0 = true := by decide +kernel
theorem clear_14 : clear 94026241 15 0 = true := by decide +kernel
theorem clear_15 : clear 1000975361 15 0 = true := by decide +kernel
theorem clear_16 : clear 536166401 15 0 = true := by decide +kernel
theorem clear_17 : clear 537349121 15 0 = true := by decide +kernel
theorem clear_18 : clear 266506241 15 0 = true := by decide +kernel
theorem clear_19 : clear 19909121 15 0 = true := by decide +kernel
theorem clear_20 : clear 20697601 15 0 = true := by decide +kernel
theorem clear_21 : clear 21091841 15 0 = true := by decide +kernel
theorem clear_22 : clear 16360961 15 0 = true := by decide +kernel
theorem clear_23 : clear 21880321 15 0 = true := by decide +kernel
theorem clear_24 : clear 14784001 15 0 = true := by decide +kernel
theorem clear_25 : clear 24640001 15 0 = true := by decide +kernel
theorem clear_26 : clear 24837121 15 0 = true := by decide +kernel
theorem clear_27 : clear 13009921 15 0 = true := by decide +kernel
theorem clear_28 : clear 47308801 15 0 = true := by decide +kernel
theorem clear_29 : clear 935925761 15 0 = true := by decide +kernel
theorem clear_30 : clear 931392001 15 0 = true := by decide +kernel
theorem clear_31 : clear 939079681 15 0 = true := by decide +kernel
theorem clear_32 : clear 939671041 15 0 = true := by decide +kernel
theorem clear_33 : clear 929420801 15 0 = true := by decide +kernel

theorem prime_prime (l : Fin 34) : (prime l).Prime := by
  have h : ∀ l, 2 ≤ prime l ∧ prime l < 2 ^ 30 := by decide +kernel
  have hc : clear (prime l) 15 0 = true := by
    fin_cases l
    exacts [clear_0, clear_1, clear_2, clear_3, clear_4, clear_5, clear_6, clear_7, clear_8, clear_9,
      clear_10, clear_11, clear_12, clear_13, clear_14, clear_15, clear_16, clear_17, clear_18, clear_19,
      clear_20, clear_21, clear_22, clear_23, clear_24, clear_25, clear_26, clear_27, clear_28, clear_29,
      clear_30, clear_31, clear_32, clear_33]
  refine Nat.prime_def_le_sqrt.2 ⟨(h l).1, fun d h2 hd => clear_spec _ 15 0 hc d (Nat.zero_le d) ?_ h2⟩
  have : (prime l).sqrt < 2 ^ 15 := Nat.sqrt_lt'.2 (by simpa using (h l).2)
  omega

theorem counts_holds : Counts := by
  refine ⟨fun l => ⟨prime_prime l, by revert l; decide +kernel⟩, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun l => ?_, ?_, fun l => ?_⟩
  · have := pow_le_two_rpow (a := 2) (p := prime l) (c := count l) (n := 13388) (prime_prime l).pos
      (by revert l; decide +kernel)
    rwa [show -(((13388 : ℕ) : ℝ) / 100) = -133.88 by norm_num, Nat.cast_ofNat] at this
  · have := pow_le_two_rpow (a := 1) (p := q) (c := 6) (n := 13799) (by decide) (by decide +kernel)
    rwa [show -(((13799 : ℕ) : ℝ) / 100) = -137.99 by norm_num, Nat.cast_one] at this
  · have := pow_le_two_rpow (a := 1) (p := primeQ l) (c := 10) (n := 27783) (prime_prime _).pos
      (by revert l; decide +kernel)
    rwa [show -(((27783 : ℕ) : ℝ) / 100) = -277.83 by norm_num, Nat.cast_one] at this
end Graupel.Keygen.Checks
