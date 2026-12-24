import Ml87.Glaze.Common.Tools.GaussShift
import Ml87.Glaze.Centred.Common.Excess
-- A part of `Common.Tools.GaussShift` that the copy in `Ml87/Glaze/Common` leaves out, with no constant changed.
/-! # Gaussians with integer centres, and distance from divergence -/
noncomputable section
open Real Finset
open scoped ENNReal
namespace Common.Gauss
variable {m : ℕ} {β : Type}
/-- For integer centres it is at most that of the continuous Gaussians. -/
theorem renyi_gauss_int {s : ℝ} (hs : s ≠ 0) (a : ℝ) (u v : ℤ) :
    renyi a (gauss s u) (gauss s v) ≤ .ofReal (exp (a * (a - 1) * ((u : ℝ) - v) ^ 2 / (2 * s ^ 2))) := by
  have t0 := theta_pos' hs 0
  have e : ∀ w : ℤ, theta s w = theta s 0 := fun w => by simpa using theta_add_int s 0 w
  rw [renyi_gauss_eq hs, e, e, ← rpow_add t0, add_sub_cancel, rpow_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ t0, ← theta_abs s, ← theta_abs s 0]
  exact mul_le_mul_of_nonneg_left (theta_le_zero (abs_pos.2 hs) _) (exp_pos _).le
/-- Distance from the Rényi sum of order 2, for each `l > 0`. -/
theorem statDist_le_of_renyi_two (p q : PMF β) (hq : ∀ x, q x ≠ 0) {R l : ℝ} (hR : 0 ≤ R) (h : renyi 2 p q ≤ .ofReal R)
    (hl : 0 < l) : statDist p q ≤ l / 4 + (R - 1) / (4 * l) := by
  have point : ∀ x, p x - q x + (q x - p x) + .ofReal (1 / l) * p x ≤
      .ofReal (l / 2 + 1 / (2 * l)) * q x + .ofReal (1 / (2 * l)) * (p x ^ (2 : ℝ) / q x ^ ((2 : ℝ) - 1)) := fun x => by
    have hQ : 0 < (q x).toReal := ENNReal.toReal_pos (hq x) (q.apply_ne_top x)
    have hP : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal (p.apply_ne_top x), ← ENNReal.ofReal_toReal (q.apply_ne_top x)]
    generalize (p x).toReal = P at *
    generalize (q x).toReal = Q at *
    have e1 : ENNReal.ofReal P - .ofReal Q + (.ofReal Q - .ofReal P) = .ofReal |P - Q| := by
      rcases le_total P Q with h | h
      · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), zero_add, ← ENNReal.ofReal_sub _ hP, abs_sub_comm,
          abs_of_nonneg (by linarith)]
      · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), add_zero, ← ENNReal.ofReal_sub _ hQ.le,
          abs_of_nonneg (by linarith)]
    rw [e1, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg hP (by norm_num),
      ← ENNReal.ofReal_div_of_pos hQ, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (abs_nonneg _) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), rpow_two]
    refine ENNReal.ofReal_le_ofReal ?_
    have key : (l / 2 + 1 / (2 * l)) * Q + 1 / (2 * l) * (P ^ 2 / Q) - (|P - Q| + 1 / l * P) =
        (l * Q - |P - Q|) ^ 2 / (2 * l * Q) := by
      rw [sub_sq (l * Q), sq_abs]; field_simp; ring
    have : 0 ≤ (l * Q - |P - Q|) ^ 2 / (2 * l * Q) := by positivity
    linarith
  have sum := ENNReal.tsum_le_tsum point
  rw [ENNReal.tsum_add, ENNReal.tsum_add (f := fun x => _ * q x), ← two_mul_excess, ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, p.tsum_coe, q.tsum_coe, mul_one, mul_one] at sum
  have s2 := sum.trans (add_le_add_right (mul_le_mul_right h _) _)
  rw [← ofReal_statDist, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by linarith [statDist_nonneg p q]) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at s2
  have e : l / 4 + (R - 1) / (4 * l) = (l / 2 + 1 / (2 * l) + 1 / (2 * l) * R - 1 / l) / 2 := by field_simp; ring
  rw [e]; linarith
/-- The distance is at most `√(R - 1)/2`, where `R` bounds the Rényi sum of order 2. -/
theorem statDist_le_sqrt (p q : PMF β) (hq : ∀ x, q x ≠ 0) {R : ℝ} (hR : 1 ≤ R) (h : renyi 2 p q ≤ .ofReal R) :
    statDist p q ≤ √(R - 1) / 2 := by
  rcases hR.eq_or_lt with rfl | h1
  · refine le_of_forall_pos_le_add fun l hl => ?_
    have := statDist_le_of_renyi_two p q hq zero_le_one h hl
    simp only [sub_self, zero_div, add_zero, sqrt_zero] at this ⊢
    linarith
  · have hl : 0 < √(R - 1) := sqrt_pos.2 (by linarith)
    refine (statDist_le_of_renyi_two p q hq (by linarith) h hl).trans_eq ?_
    have := mul_self_sqrt (show 0 ≤ R - 1 by linarith)
    field_simp; nlinarith
end Common.Gauss
