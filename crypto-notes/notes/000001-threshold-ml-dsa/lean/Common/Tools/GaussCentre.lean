import Common.Tools.GaussMass
import Common.Tools.StatDist
/-! # A discrete Gaussian moves by at most `5 δ / s` when its real centre moves by `δ` -/
noncomputable section
open Real
open scoped ENNReal
namespace Common.Gauss

theorem rho_gap {s : ℝ} (hs : 0 < s) {y d : ℝ} (hd : |d| ≤ s) :
    rho s y - rho s (y + d) ≤ 3 / 2 * (|d| / s) * rho (√2 * s) y := by
  have r2 : (√2 * s) ^ 2 = 2 * s ^ 2 := by rw [mul_pow, sq_sqrt zero_le_two]
  have s2 : 0 < s ^ 2 := by positivity
  set g := ((y + d) ^ 2 - y ^ 2) / (2 * s ^ 2)
  have e1 : rho s (y + d) = rho s y * exp (-g) := by
    rw [rho, rho, ← exp_add]; congr 1; simp only [g]; ring
  have e2 : rho (√2 * s) y = rho s y * exp ((|y| / s) ^ 2 / 4) := by
    rw [rho, rho, ← exp_add, r2, div_pow, sq_abs]; congr 1; field_simp; ring
  have t : |y| / s ≤ exp ((|y| / s) ^ 2 / 4) := by
    nlinarith [add_one_le_exp ((|y| / s) ^ 2 / 4), sq_nonneg (|y| / s / 2 - 1)]
  have o : 1 ≤ exp ((|y| / s) ^ 2 / 4) := one_le_exp (by positivity)
  have g1 : g ≤ |d| / s * (|y| / s + 1 / 2) := by
    have a : (y + d) ^ 2 - y ^ 2 ≤ |d| * (2 * |y| + s) := by
      have : d * y ≤ |d| * |y| := by rw [← abs_mul]; exact le_abs_self _
      have : d ^ 2 ≤ |d| * s := by rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_left hd (abs_nonneg d)
      nlinarith
    calc g ≤ |d| * (2 * |y| + s) / (2 * s ^ 2) := div_le_div_of_nonneg_right a (by positivity)
      _ = _ := by field_simp
  have k : 0 ≤ |d| / s := by positivity
  have g2 : g ≤ 3 / 2 * (|d| / s) * exp ((|y| / s) ^ 2 / 4) := by
    nlinarith [mul_le_mul_of_nonneg_left (show |y| / s + 1 / 2 ≤ 3 / 2 * exp ((|y| / s) ^ 2 / 4) by linarith) k]
  have p := rho_pos s y
  rw [e1, e2]
  nlinarith [add_one_le_exp (-g), mul_le_mul_of_nonneg_left g2 p.le, mul_le_mul_of_nonneg_left (add_one_le_exp (-g)) p.le]

theorem excess_centre {s u u' : ℝ} (hs : 2 ≤ s) (hd : |u - u'| ≤ s) (ht : theta s u' ≤ theta s u) :
    excess (gauss s u) (gauss s u') ≤ .ofReal (5 * |u - u'| / s) := by
  have s0 : 0 < s := by linarith
  have r1 : (1 : ℝ) ≤ √2 := one_le_sqrt.2 one_le_two
  have r2 : √2 ≤ (3 / 2 : ℝ) := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have w0 : 0 < √2 * s := by positivity
  have t := theta_pos s0 u; have t' := theta_pos s0 u'; have tw := theta_pos w0 u
  set c := 3 / 2 * (|u - u'| / s) * (theta (√2 * s) u / theta s u)
  have c0 : 0 ≤ c := by positivity
  have each (x : ℤ) : gauss s u x - gauss s u' x ≤ .ofReal c * gauss (√2 * s) u x := by
    rw [gauss_apply s0.ne', gauss_apply s0.ne', gauss_apply w0.ne', ← ENNReal.ofReal_mul c0,
      ← ENNReal.ofReal_sub _ (div_pos (rho_pos _ _) t').le]
    refine ENNReal.ofReal_le_ofReal ?_
    have a := rho_gap s0 (y := x - u) hd
    rw [show (x : ℝ) - u + (u - u') = x - u' by ring] at a
    calc _ ≤ rho s (x - u) / theta s u - rho s (x - u') / theta s u :=
          sub_le_sub_left (div_le_div_of_nonneg_left (rho_pos _ _).le t' ht) _
      _ ≤ 3 / 2 * (|u - u'| / s) * rho (√2 * s) (x - u) / theta s u := by
          rw [← sub_div]; exact div_le_div_of_nonneg_right a t.le
      _ = _ := by
          simp only [c]; generalize rho (√2 * s) (x - u) = r; generalize theta (√2 * s) u = w at tw; field_simp
  refine (ENNReal.tsum_le_tsum each).trans ?_
  rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have d : delta 2 ≤ 1 / 4 := delta_two_le.trans ((rpow_le_rpow_of_exponent_le one_le_two
    (by norm_num : -(112.9 : ℝ) ≤ -2)).trans_eq (by rw [rpow_neg zero_le_two, rpow_two]; norm_num))
  have d0 := delta_nonneg 2
  have m1 := (theta_mem two_pos hs u).1
  have m2 := (theta_mem (s := √2 * s) two_pos (by nlinarith) u).2
  have q : 0 < s * √(2 * π) := by positivity
  have ratio : theta (√2 * s) u / theta s u ≤ 5 / 2 := by
    rw [div_le_iff₀ t]
    have : √2 * s * √(2 * π) * (1 + delta 2) ≤ 3 / 2 * (s * √(2 * π)) * (5 / 4) := by
      rw [mul_assoc √2]
      exact mul_le_mul (mul_le_mul_of_nonneg_right r2 q.le) (by linarith) (by linarith) (by positivity)
    nlinarith
  have k : 0 ≤ |u - u'| / s := by positivity
  have := mul_le_mul_of_nonneg_left ratio k
  simp only [c]; rw [mul_div_assoc]; nlinarith

/-- From width 2 on, a move of the centre by `δ` moves the distribution by at most `5 δ / s`. -/
theorem statDist_gauss_centre {s : ℝ} (hs : 2 ≤ s) (u u' : ℝ) : statDist (gauss s u) (gauss s u') ≤ 5 * |u - u'| / s := by
  have s0 : 0 < s := by linarith
  rcases le_or_gt |u - u'| s with hd | hd
  · refine (statDist_le_iff (by positivity)).2 ?_
    rcases le_total (theta s u') (theta s u) with ht | ht
    · exact excess_centre hs hd ht
    · rw [excess_comm, abs_sub_comm]; exact excess_centre hs (by rwa [abs_sub_comm]) ht
  · exact (statDist_le_one _ _).trans (by rw [le_div_iff₀ s0]; linarith)
end Common.Gauss
