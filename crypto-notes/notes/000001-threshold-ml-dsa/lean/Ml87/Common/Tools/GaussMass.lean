import Ml87.Common.Tools.GaussTheta
-- A copy of `Common.Tools.GaussMass` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Masses of the discrete Gaussian on ℤ: ratios and residue classes -/
noncomputable section
open Real
open scoped ENNReal
namespace Common.Gauss

/-! ## Scaling of the Gaussian function -/

/-- Scaling: `ρ_s(m x) = ρ_{s/m}(x)`. -/
lemma rho_mul {m : ℝ} (hm : m ≠ 0) (s x : ℝ) : rho s (m * x) = rho (s / m) x := by
  unfold rho; congr 1
  by_cases hs : s = 0
  · simp [hs]
  · field_simp

/-! ## Masses and their ratios -/

theorem gauss_pos {s : ℝ} (hs : s ≠ 0) (u : ℝ) (x : ℤ) : 0 < gauss s u x := by
  rw [gauss_apply hs]; exact ENNReal.ofReal_pos.2 (div_pos (rho_pos _ _) (theta_pos' hs u))

/-- The ratio of two masses around one centre. -/
theorem gauss_ratio {s : ℝ} (hs : s ≠ 0) (u : ℝ) (x y : ℤ) :
    gauss s u x = .ofReal (exp ((((y : ℝ) - u) ^ 2 - ((x : ℝ) - u) ^ 2) / (2 * s ^ 2))) * gauss s u y := by
  rw [gauss_apply hs, gauss_apply hs, ← ENNReal.ofReal_mul (exp_pos _).le, ← mul_div_assoc, rho, rho, ← exp_add]
  congr 3; ring

/-! ## Residue classes -/

/-- The mass of the class of `x` modulo `m`. -/
theorem tsum_gauss_class {s : ℝ} (hs : s ≠ 0) (u : ℝ) {m : ℤ} (hm : m ≠ 0) (x : ℤ) :
    ∑' k : ℤ, gauss s u (x + m * k) = .ofReal (theta (s / m) ((u - x) / m) / theta s u) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have e : ∀ k : ℤ, rho s (((x + m * k : ℤ) : ℝ) - u) = rho (s / m) (k - (u - x) / m) := fun k => by
    rw [← rho_mul hm']; congr 1; push_cast; field_simp; ring
  simp only [gauss_apply hs, e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => div_nonneg (rho_pos _ _).le (theta_pos' hs u).le)
    ((summable_rho' (div_ne_zero hs hm') _).div_const _), tsum_div_const]
  rfl

/-- Smoothing of `mℤ`: `m` times the mass of any class lies within `(δ(s/m) + δ(s))/(1 - δ(s))` of 1. -/
theorem class_near {s : ℝ} (hs : 1 ≤ s) (u : ℝ) {m : ℕ} (hm : 0 < m) (x : ℤ) :
    |m * (∑' k : ℤ, gauss s u (x + m * k)).toReal - 1| ≤ (delta (s / m) + delta s) / (1 - delta s) := by
  have hs0 : 0 < s := by linarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hq : 0 < 1 - delta s := by linarith [delta_lt_one hs]
  have ht := theta_pos hs0 u
  have hsm : 0 < s / m := div_pos hs0 hm'
  rw [tsum_gauss_class hs0.ne' u (by exact_mod_cast hm.ne'), Int.cast_natCast,
    ENNReal.toReal_ofReal (div_nonneg (theta_pos hsm _).le ht.le)]
  have hc : 0 < s * √(2 * π) := by positivity
  have h1 := theta_abs_sub_le hsm ((u - x) / m)
  have h2 := theta_abs_sub_le hs0 u
  have h3 := (theta_mem hs0 le_rfl u).1
  have e : (m : ℝ) * (theta (s / m) ((u - x) / m) / theta s u) - 1 =
      (m * (theta (s / m) ((u - x) / m) - s / m * √(2 * π)) - (theta s u - s * √(2 * π))) / theta s u := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos ht]
  have h4 : |m * (theta (s / m) ((u - x) / m) - s / m * √(2 * π)) - (theta s u - s * √(2 * π))| ≤
      s * √(2 * π) * (delta (s / m) + delta s) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hm']
    have : (m : ℝ) * |theta (s / m) ((u - x) / m) - s / m * √(2 * π)| ≤ s * √(2 * π) * delta (s / m) :=
      (mul_le_mul_of_nonneg_left h1 hm'.le).trans_eq (by field_simp)
    linarith
  calc _ ≤ s * √(2 * π) * (delta (s / m) + delta s) / (s * √(2 * π) * (1 - delta s)) := by
        have := delta_nonneg s
        have := delta_nonneg (s / m)
        gcongr
    _ = _ := by field_simp

end Common.Gauss
