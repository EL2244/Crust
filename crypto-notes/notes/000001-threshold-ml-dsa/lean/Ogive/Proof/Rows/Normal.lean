import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! # The normal integral and its Taylor sum -/
noncomputable section
namespace Ogive.Ints.Normal
open Real Finset

/-- The integral of exp (-t²/2) from 0 to x. -/
def area (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, exp (-t ^ 2 / 2)
theorem bell_int (a b : ℝ) : IntervalIntegrable (fun t : ℝ => exp (-t ^ 2 / 2)) MeasureTheory.volume a b :=
  Continuous.intervalIntegrable (by fun_prop) a b
theorem area_sub (a b : ℝ) : area b - area a = ∫ t in a..b, exp (-t ^ 2 / 2) :=
  intervalIntegral.integral_interval_sub_left (bell_int _ _) (bell_int _ _)
theorem area_mono {a b : ℝ} (h : a ≤ b) : 0 ≤ area b - area a := by
  rw [area_sub]; exact intervalIntegral.integral_nonneg h fun _ _ => (exp_pos _).le
theorem area_lip (a b : ℝ) : |area b - area a| ≤ |b - a| := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1) (f := fun t : ℝ => exp (-t ^ 2 / 2)) fun t _ => by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact exp_le_one_iff.2 (by nlinarith [sq_nonneg t])
  rwa [← area_sub, one_mul] at this

theorem exp_near (N : ℕ) (hN : 441 ≤ N) {z : ℝ} (h : |z| ≤ 221) :
    |exp z - ∑ m ∈ range N, z ^ m / m.factorial| ≤ 221 ^ N / N.factorial * 2 := by
  have n : (441 : ℝ) ≤ N := by exact_mod_cast hN
  have := Complex.exp_bound' (x := z) (n := N) (by
    rw [Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by positivity)]; push_cast; linarith)
  have e : Complex.exp z - ∑ m ∈ range N, (z : ℂ) ^ m / m.factorial = ((exp z - ∑ m ∈ range N, z ^ m / m.factorial : ℝ) : ℂ) := by
    push_cast; rfl
  rw [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at this
  exact this.trans (by gcongr)

/-- The Taylor sum of the area, over x, at y = x²/2. -/
def series (y : ℝ) (n : ℕ) : ℝ := ∑ j ∈ range n, (-y) ^ j / (j.factorial * (2 * j + 1))
theorem integral_series (N : ℕ) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, ∑ m ∈ range N, (-t ^ 2 / 2) ^ m / m.factorial = x * series (x ^ 2 / 2) N := by
  rw [intervalIntegral.integral_finsetSum fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _, series, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  have e (t : ℝ) : (-t ^ 2 / 2) ^ m = (-1 / 2) ^ m * t ^ (2 * m) := by rw [pow_mul, ← mul_pow]; congr 1; ring
  simp only [e, ← neg_div]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), pow_succ]
  push_cast
  field_simp
  ring
theorem area_series (N : ℕ) (hN : 441 ≤ N) {x : ℝ} (h : |x| ≤ 21) :
    |area x - x * series (x ^ 2 / 2) N| ≤ 221 ^ N / N.factorial * 2 * 21 := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (C := 221 ^ N / N.factorial * 2)
    (f := fun t : ℝ => exp (-t ^ 2 / 2) - ∑ m ∈ range N, (-t ^ 2 / 2) ^ m / m.factorial) fun t ht => by
      have a : |t| ≤ 21 := by
        obtain ⟨l, u⟩ := abs_le.1 h
        exact abs_le.2 ⟨(le_min (by norm_num) l).trans ht.1.le, ht.2.trans (max_le (by norm_num) u)⟩
      refine exp_near N hN (abs_le.2 ⟨?_, ?_⟩) <;> nlinarith [sq_nonneg t, sq_abs t, abs_nonneg t]
  rw [intervalIntegral.integral_sub (bell_int _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), integral_series, sub_zero] at this
  exact this.trans (by gcongr)
end Ogive.Ints.Normal
