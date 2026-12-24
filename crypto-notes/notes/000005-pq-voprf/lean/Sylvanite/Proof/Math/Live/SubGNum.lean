import Mathlib
/-! Rational upper bounds for exponentials, cheap to evaluate in the kernel. params/live.py mirrors them. -/
open Finset
namespace Sylvanite.Live

/-- The first `n` terms of the series of `exp y`. -/
def expLow (y : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => expLow y n + y ^ n / n.factorial

/-- The first `n` terms of the series of `-log (1 - u)`. -/
def logLow (u : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => logLow u n + u ^ (n + 1) / (n + 1)

/-- Rounds up to a multiple of `2^-64`. -/
def roundUp (x : ℚ) : ℚ := (⌈x * 2 ^ 64⌉ : ℚ) / 2 ^ 64

/-- At least `min 1 (exp e)`. -/
def expUp (e : ℚ) : ℚ := if e ≤ 0 then roundUp (1 / expLow ((⌊-e * 2 ^ 32⌋ : ℚ) / 2 ^ 32) 96) else 1

/-- At least `-log (1 - u)` for `0 ≤ u < 1`. -/
def negLogUp (u : ℚ) : ℚ := roundUp (logLow u 48 + u ^ 49 / (1 - u))

/-- At least `min 1 ((1 - u)^-n exp (-x))`. -/
def gammaUp (n : ℕ) (u x : ℚ) : ℚ := expUp (n * negLogUp u - x)

theorem le_roundUp (x : ℚ) : x ≤ roundUp x := by
  rw [roundUp, le_div_iff₀ (by positivity)]; exact Int.le_ceil _

theorem expLow_cast (y : ℚ) (n : ℕ) :
    (expLow y n : ℝ) = ∑ i ∈ range n, (y : ℝ) ^ i / i.factorial := by
  induction n with
  | zero => simp [expLow]
  | succ n ih => rw [sum_range_succ, ← ih, expLow]; push_cast; rfl

theorem logLow_cast (u : ℚ) (n : ℕ) :
    (logLow u n : ℝ) = ∑ i ∈ range n, (u : ℝ) ^ (i + 1) / (i + 1) := by
  induction n with
  | zero => simp [logLow]
  | succ n ih => rw [sum_range_succ, ← ih, logLow]; push_cast; rfl

theorem exp_le_expUp {e : ℚ} (he : e ≤ 0) : Real.exp e ≤ expUp e := by
  rw [expUp, if_pos he]
  set y : ℚ := (⌊-e * 2 ^ 32⌋ : ℚ) / 2 ^ 32 with hy
  have h0 : 0 ≤ y := div_nonneg
    (by exact_mod_cast Int.floor_nonneg.2 (by nlinarith [show (0 : ℚ) < 2 ^ 32 by positivity]))
    (by positivity)
  have h1 : y ≤ -e := by rw [hy, div_le_iff₀ (by positivity)]; exact Int.floor_le _
  have h0' : (0 : ℝ) ≤ y := by exact_mod_cast h0
  have h1' : (y : ℝ) ≤ -e := by exact_mod_cast h1
  have h2 := Real.sum_le_exp_of_nonneg h0' 96
  have h3 : (0 : ℝ) < expLow y 96 := by
    rw [expLow_cast, sum_range_succ']
    have : 0 ≤ ∑ i ∈ range 95, (y : ℝ) ^ (i + 1) / (i + 1).factorial :=
      sum_nonneg fun _ _ => by positivity
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]; linarith
  refine le_trans ?_ (Rat.cast_le.2 (le_roundUp _))
  rw [← expLow_cast] at h2
  push_cast
  rw [le_div_iff₀ h3]
  calc _ ≤ Real.exp e * Real.exp (-e) := by gcongr; exact h2.trans (Real.exp_le_exp.2 h1')
    _ = 1 := by rw [← Real.exp_add]; simp

theorem expUp_nonneg (e : ℚ) : 0 ≤ expUp e := by
  by_cases he : e ≤ 0
  · exact_mod_cast (Real.exp_pos _).le.trans (exp_le_expUp he)
  · rw [expUp, if_neg he]; exact zero_le_one

theorem min_le_expUp {x : ℝ} {e : ℚ} (h : x ≤ e) : min 1 (Real.exp x) ≤ expUp e := by
  by_cases he : e ≤ 0
  · exact (min_le_right ..).trans ((Real.exp_le_exp.2 h).trans (exp_le_expUp he))
  · rw [expUp, if_neg he]; simp

/-- A probability below `exp x` is below `expUp e` for `x ≤ e`. -/
theorem le_expUp {a : ENNReal} {x : ℝ} {e : ℚ} (h1 : a ≤ 1) (h : a ≤ ENNReal.ofReal (Real.exp x))
    (hx : x ≤ e) : a ≤ ENNReal.ofReal (expUp e) := by
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (min_le_expUp hx))
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
  exact le_min h1 h

theorem neg_log_le {u : ℚ} (h0 : 0 ≤ u) (h1 : u < 1) : -Real.log (1 - u) ≤ negLogUp u := by
  have h0' : (0 : ℝ) ≤ u := by exact_mod_cast h0
  have h1' : (u : ℝ) < 1 := by exact_mod_cast h1
  have h := Real.abs_log_sub_add_sum_range_le (x := u) (by rwa [abs_of_nonneg h0']) 48
  rw [abs_of_nonneg h0', ← logLow_cast] at h
  refine le_trans ?_ (Rat.cast_le.2 (le_roundUp _))
  push_cast
  linarith [(abs_le.1 h).1]

theorem inv_pow_le_exp {u : ℚ} (h0 : 0 ≤ u) (h1 : u < 1) (n : ℕ) :
    (1 - u : ℝ)⁻¹ ^ n ≤ Real.exp (n * negLogUp u) := by
  have h1' : (0 : ℝ) < 1 - u := by have : (u : ℝ) < 1 := by exact_mod_cast h1
                                   linarith
  rw [Real.exp_nat_mul]
  gcongr
  rw [← Real.exp_log h1', ← Real.exp_neg]
  exact Real.exp_le_exp.2 (neg_log_le h0 h1)

/-- A probability below `(1 - u)^-n exp y` is below `gammaUp n u x` for `y ≤ -x`. -/
theorem le_gammaUp {a : ENNReal} {n : ℕ} {u x : ℚ} {y : ℝ} (h0 : 0 ≤ u) (hu : u < 1) (h1 : a ≤ 1)
    (h : a ≤ ENNReal.ofReal ((1 - u : ℝ)⁻¹ ^ n * Real.exp y)) (hy : y ≤ -x) :
    a ≤ ENNReal.ofReal (gammaUp n u x) := by
  refine le_expUp (x := n * negLogUp u + y) h1 (h.trans (ENNReal.ofReal_le_ofReal ?_)) ?_
  · rw [Real.exp_add]; gcongr; exact inv_pow_le_exp h0 hu n
  · push_cast; linarith

example : gammaUp 16 (1 / 3) 10 ≤ 3 / 100 ∧ expUp (-44) ≤ 2 / 2 ^ 64 := by decide +kernel

end Sylvanite.Live
