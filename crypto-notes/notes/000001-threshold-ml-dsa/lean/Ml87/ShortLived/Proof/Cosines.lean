import Ml87.ShortLived.Ledger
-- A copy of `ShortLived.Proof.Cosines` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The table of cosines is within 1/2 of `2^16 cos(π k/256)`

A Taylor polynomial of degree 12 at a rational point near `π k/256` gives each of the 129 values, and the symmetries of the
cosine give the rest. -/
noncomputable section
namespace ShortLived
open Finset

/-- The Taylor polynomial of the cosine up to degree 12. -/
def taylor {K : Type} [Field K] (x : K) : K :=
  1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600

theorem cos_taylor {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) : |Real.cos x - taylor x| ≤ x ^ 14 / 43589145600 := by
  have hn : ‖(x : ℂ) * Complex.I‖ = x := by simp [abs_of_nonneg h0]
  have hb := Complex.exp_bound' (x := x * Complex.I) (n := 14) (by rw [hn]; push_cast; linarith)
  rw [hn] at hb
  have hre : (Complex.exp (x * Complex.I) - ∑ m ∈ range 14, (x * Complex.I) ^ m / m.factorial).re =
      Real.cos x - taylor x := by
    have hs : ∑ m ∈ range 14, ((x : ℂ) * Complex.I) ^ m / m.factorial =
        ((taylor x : ℝ) : ℂ) + ((x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 +
          x ^ 13 / 6227020800 : ℝ) : ℂ) * Complex.I := by
      simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial, taylor]
      push_cast
      have i2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination ((x : ℂ) ^ 2 / 2 + x ^ 3 / 6 * Complex.I + x ^ 4 / 24 * (Complex.I ^ 2 - 1) +
        x ^ 5 / 120 * Complex.I * (Complex.I ^ 2 - 1) + x ^ 6 / 720 * (Complex.I ^ 4 - Complex.I ^ 2 + 1) +
        x ^ 7 / 5040 * Complex.I * (Complex.I ^ 4 - Complex.I ^ 2 + 1) +
        x ^ 8 / 40320 * (Complex.I ^ 6 - Complex.I ^ 4 + Complex.I ^ 2 - 1) +
        x ^ 9 / 362880 * Complex.I * (Complex.I ^ 6 - Complex.I ^ 4 + Complex.I ^ 2 - 1) +
        x ^ 10 / 3628800 * (Complex.I ^ 8 - Complex.I ^ 6 + Complex.I ^ 4 - Complex.I ^ 2 + 1) +
        x ^ 11 / 39916800 * Complex.I * (Complex.I ^ 8 - Complex.I ^ 6 + Complex.I ^ 4 - Complex.I ^ 2 + 1) +
        x ^ 12 / 479001600 * (Complex.I ^ 10 - Complex.I ^ 8 + Complex.I ^ 6 - Complex.I ^ 4 + Complex.I ^ 2 - 1) +
        x ^ 13 / 6227020800 * Complex.I *
          (Complex.I ^ 10 - Complex.I ^ 8 + Complex.I ^ 6 - Complex.I ^ 4 + Complex.I ^ 2 - 1)) * i2
    rw [hs, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero]
  rw [← hre]
  refine (Complex.abs_re_le_norm _).trans (hb.trans (le_of_eq ?_))
  norm_num [Nat.factorial]; ring

/-- A rational value just under `π`. -/
def piLow : ℚ := 314159265358979323846 / 10 ^ 20
/-- The test of entry `k` in rational numbers. -/
def entryOk (k : ℕ) : Bool :=
  let x : ℚ := piLow * k / 256
  decide (|(cosines.getD k 0 : ℚ) - 65536 * taylor x| + 65536 * (x ^ 14 / 43589145600 + 1 / 10 ^ 20) ≤ 1 / 2)
theorem entries_ok : ∀ k < 129, entryOk k = true := by decide +kernel

theorem entry_close {k : ℕ} (hk : k ≤ 128) : |(cosines.getD k 0 : ℝ) - 65536 * Real.cos (Real.pi * k / 256)| ≤ 1 / 2 := by
  have h := entries_ok k (by omega)
  simp only [entryOk, decide_eq_true_eq] at h
  have h' : |((cosines.getD k 0 : ℤ) : ℝ) - 65536 * taylor ((piLow : ℝ) * k / 256)| +
      65536 * (((piLow : ℝ) * k / 256) ^ 14 / 43589145600 + 1 / 10 ^ 20) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 h
    simpa only [taylor, Rat.cast_add, Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_one,
      Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_natCast] using this
  have hp : (piLow : ℝ) = 3.14159265358979323846 := by simp only [piLow]; norm_num
  have hk' : (k : ℝ) ≤ 128 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have l := Real.pi_gt_d20; have u := Real.pi_lt_d20
  set x : ℝ := (piLow : ℝ) * k / 256 with hx
  have t := cos_taylor (x := x) (by rw [hx, hp]; positivity) (by rw [hx, hp]; nlinarith)
  have c := Real.abs_cos_sub_cos_le (Real.pi * k / 256) x
  have d : |Real.pi * k / 256 - x| ≤ 1 / 10 ^ 20 := by
    rw [hx, hp, abs_le]; constructor <;> nlinarith
  rw [abs_le] at t c ⊢
  have a := abs_le.1 (le_refl |((cosines.getD k 0 : ℤ) : ℝ) - 65536 * taylor x|)
  constructor <;> linarith [a.1, a.2, t.1, t.2, c.1, c.2]

/-- Each value of the table lies within 1/2 of the scaled cosine. -/
theorem cosTab_close (k : ℕ) : |(cosTab k : ℝ) - 65536 * Real.cos (Real.pi * k / 256)| ≤ 1 / 2 := by
  have per : Real.cos (Real.pi * k / 256) = Real.cos (Real.pi * (k % 512 : ℕ) / 256) := by
    conv_lhs => rw [← Nat.mod_add_div k 512]
    rw [← Real.cos_add_nat_mul_two_pi (Real.pi * (k % 512 : ℕ) / 256) (k / 512)]
    congr 1; push_cast; ring
  rw [per]
  have hr : k % 512 < 512 := Nat.mod_lt _ (by norm_num)
  unfold cosTab
  generalize k % 512 = r at hr ⊢
  have fold : Real.cos (Real.pi * r / 256) = Real.cos (Real.pi * ((if 256 < r then 512 - r else r : ℕ) : ℝ) / 256) := by
    split_ifs with h
    · rw [Nat.cast_sub hr.le, ← Real.cos_two_pi_sub]; congr 1; push_cast; ring
    · rfl
  rw [fold]
  have hm : (if 256 < r then 512 - r else r) ≤ 256 := by split_ifs <;> omega
  simp only
  generalize (if 256 < r then 512 - r else r) = m at hm ⊢
  split_ifs with h
  · have e := entry_close (k := 256 - m) (by omega)
    have : Real.cos (Real.pi * m / 256) = -Real.cos (Real.pi * ((256 - m : ℕ) : ℝ) / 256) := by
      rw [Nat.cast_sub hm, ← Real.cos_pi_sub]; congr 1; push_cast; ring
    rw [this]; push_cast
    rw [← abs_neg]; convert e using 2; ring
  · exact entry_close (by omega)
end ShortLived
