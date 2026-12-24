import Common.Hops.Proof.HiddenBase
import Graupel.Proof.GammaPeak
import Graupel.Proof.GammaSums
open Common.Gauss Common.Hop.Key
noncomputable section
namespace Graupel.Proof.Gamma
open Classical Real Common
open scoped ENNReal
variable {f : ℝ → ℝ} {m c G t₀ : ℝ}

def off (a : ℝ) : PMF ℝ := (noisyRound a).map fun z : ℤ => z - a
def grid (bits : ℕ) : PMF ℝ := (gauss (2 * 2 ^ bits)).map fun z : ℤ => z / 2 ^ bits
def dev (m : ℝ) : ℝ := √(1 / (2 * m))
theorem rho_dev (hm : 0 < m) (x : ℝ) : rho (dev m) x = exp (-(m * x ^ 2)) := by
  rw [rho, dev, sq_sqrt (by positivity)]; congr 1; field_simp
theorem one_le_dev (hm : 0 < m) (h : m ≤ 1 / 2) : 1 ≤ dev m :=
  one_le_sqrt.2 ((le_div_iff₀ (by positivity)).2 (by linarith))

theorem above (a : ℝ) (hm : 0 < m) (h2 : m ≤ 1 / 2) (hc : 0 ≤ c)
    (hf : ∀ t, |t| ≤ 27 → rho 2 t * f t ≤ c * exp (G * (t - t₀) - m * (t - t₀) ^ 2)) :
    avg (off a) (fun t => .ofReal (f t)) ≤
      .ofReal (c * (exp (G ^ 2 / (4 * m)) * (dev m * (1 + 1 / 2 ^ 27)) / (2 * (1 - 1 / 2 ^ 26)))) := by
  have i := inner_ge (s := 2) (T := 27) (by norm_num) (by norm_num) a
  have i0 := inner_pos (s := 2) (T := 27) (by norm_num) (by norm_num) a
  have d := one_le_dev hm h2
  have k : 0 ≤ c * exp (G ^ 2 / (4 * m)) / inner 2 a 27 := by positivity
  have term (z : ℤ) : noisyRound a z * .ofReal (f (z - a)) ≤ .ofReal (c * exp (G ^ 2 / (4 * m)) / inner 2 a 27) *
      .ofReal (rho (dev m) (z - (a + t₀ + G / (2 * m)))) := by
    rw [cut_apply, ← ENNReal.ofReal_mul (div_nonneg (kept_nonneg _) i0.le), ← ENNReal.ofReal_mul k, kept]
    refine ENNReal.ofReal_le_ofReal ?_
    split_ifs with h
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ((hf _ h).trans_eq ?_) i0.le
      rw [rho_dev hm, mul_assoc, ← exp_add]; congr 2; field_simp; ring
    · rw [zero_div, zero_mul]; exact mul_nonneg k (rho_pos ..).le
  rw [off, avg_map]
  refine (ENNReal.tsum_le_tsum term).trans ?_
  rw [ENNReal.tsum_mul_left, tsum_rho (by linarith), ← ENNReal.ofReal_mul k]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) i)
    (theta_le d _) (theta_pos (by linarith) _).le (by positivity)).trans_eq ?_)
  field_simp

theorem below {bits : ℕ} {z₀ : ℤ} (h₀ : |(z₀ : ℝ) / 2 ^ bits| ≤ 27) (h8 : 1 / 8 ≤ m) (h2 : m ≤ 1 / 2) (hc : 0 ≤ c)
    (hf : ∀ t, |t| ≤ 43 → c * exp (G * (t - z₀ / 2 ^ bits) - m * (t - z₀ / 2 ^ bits) ^ 2) ≤ rho 2 t * f t) :
    .ofReal (c * (dev m * (1 - 1 / 2 ^ 26) / (2 * (1 + 1 / 2 ^ 27)))) ≤
      avg (grid bits) fun t => if |t| ≤ 43 then .ofReal (f t) else 0 := by
  have hm : 0 < m := by linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2 ^ bits := ⟨_, rfl⟩
  have D1 : 1 ≤ D := hD ▸ one_le_pow₀ one_le_two
  have D0 : 0 < D := by linarith
  have d := one_le_dev hm h2
  have d2 : dev m ≤ 2 := sqrt_le_iff.2 ⟨zero_le_two, (div_le_iff₀ (by positivity)).2 (by linarith)⟩
  have θ := theta_pos (s := 2 * D) (by positivity) 0
  rw [grid, avg_map]
  rw [← hD] at h₀ hf ⊢
  obtain ⟨A, hA⟩ : ∃ A : ℤ → ℝ≥0∞, A = fun z => gauss (2 * D) 0 z * if |(z : ℝ) / D| ≤ 43 then .ofReal (f (z / D)) else 0 := ⟨_, rfl⟩
  have one (j : ℤ) (hj : |(j : ℝ)| ≤ 16 * D) :
      .ofReal (c / theta (2 * D) 0 * exp (G * (j / D)) * rho (dev m * D) (j - 0)) ≤ A (z₀ + j) := by
    have e : ((z₀ + j : ℤ) : ℝ) / D = z₀ / D + j / D := by push_cast; ring
    have near : |((z₀ + j : ℤ) : ℝ) / D| ≤ 43 := by
      have : |(j : ℝ) / D| ≤ 16 := by rw [abs_div, abs_of_pos D0, div_le_iff₀ D0]; exact hj
      rw [e]; exact (abs_add_le ..).trans (by linarith)
    have r (s x : ℝ) : rho (s * D) (x - 0) = rho s (x / D) := by rw [rho, rho]; congr 1; field_simp; ring
    rw [hA]
    simp only [if_pos near]
    rw [gauss_apply (by positivity), ← ENNReal.ofReal_mul (div_nonneg (rho_pos ..).le θ.le), r, r, div_mul_eq_mul_div (rho _ _)]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (hf _ near) θ.le))
    rw [e, add_sub_cancel_left, rho_dev hm, sub_eq_add_neg, exp_add]; ring
  have pair (j : ℤ) : 2 * (.ofReal (c / theta (2 * D) 0) * .ofReal (kept (dev m * D) 0 (16 * D) j)) ≤ A (z₀ + j) + A (z₀ - j) := by
    unfold kept; split_ifs with hj
    · rw [sub_zero] at hj
      refine le_trans ?_ (add_le_add (one j hj) (one (-j) (by simpa using hj)))
      have ρ := rho_pos (dev m * D) (j - 0)
      have e : rho (dev m * D) (((-j : ℤ) : ℝ) - 0) = rho (dev m * D) (j - 0) := by simp [rho]
      rw [e, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul zero_le_two]
      have : 2 ≤ exp (G * (j / D)) + exp (G * (((-j : ℤ) : ℝ) / D)) := by
        have := add_one_le_exp (G * (j / D)); have := add_one_le_exp (G * (((-j : ℤ) : ℝ) / D))
        have : G * (((-j : ℤ) : ℝ) / D) = -(G * (j / D)) := by push_cast; ring
        linarith
      exact ENNReal.ofReal_le_ofReal (by
        nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ c / theta (2 * D) 0 * rho (dev m * D) (j - 0) by positivity)])
    · simp
  have sum := ENNReal.tsum_le_tsum pair
  rw [ENNReal.tsum_add, show ∑' j, A (z₀ + j) = _ from (Equiv.addLeft z₀).tsum_eq A,
    show ∑' j, A (z₀ - j) = _ from (Equiv.subLeft z₀).tsum_eq A, ← two_mul, ENNReal.tsum_mul_left,
    ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top, ENNReal.tsum_mul_left, tsum_kept (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at sum
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (sum.trans_eq (by rw [hA]; rfl))
  refine le_trans (le_of_eq ?_) (mul_le_mul (div_le_div_of_nonneg_left hc θ (theta_le (by linarith) 0))
    (inner_ge (by nlinarith) (by nlinarith) 0) (by positivity) (by positivity))
  field_simp

theorem line {bits : ℕ} (h : Between f 0.13 1.7e-8) (hb : 11 ≤ bits) (a : ℝ) : avg (off a) (fun t => .ofReal (f t)) ≤
    .ofReal (1 + 5e-7) * avg (grid bits) fun t => if |t| ≤ 43 then .ofReal (f t) else 0 := by
  obtain ⟨z₀, G, G', m, h₀, m0, m1, slope, up, down⟩ := h.peak (by norm_num) (n := 2 ^ bits) (by positivity)
  push_cast at h₀ slope up down
  have c0 := mul_nonneg (rho_pos 2 (z₀ / 2 ^ bits)).le (h _ (h₀.trans (by norm_num))).1
  refine (above a (by linarith) (by linarith) c0 up).trans (le_trans ?_
    (mul_le_mul_right (below h₀ (by linarith) (by linarith) c0 down) _))
  rw [← ENNReal.ofReal_mul (by norm_num), mul_left_comm (1 + 5e-7)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ c0)
  have D : (2048 : ℝ) ≤ 2 ^ bits := le_trans (by norm_num) (pow_le_pow_right₀ one_le_two hb)
  have g : |G'| ≤ 0.26 / 2048 := slope.trans (div_le_div₀ (by norm_num) (by linarith) (by norm_num) D)
  have y : G' ^ 2 / (4 * (m - 1.7e-8)) ≤ 3.3e-8 := by
    have := sq_abs G' ▸ pow_le_pow_left₀ (abs_nonneg _) g 2
    rw [div_le_iff₀ (by linarith)]; linarith
  have y0 : 0 ≤ G' ^ 2 / (4 * (m - 1.7e-8)) := div_nonneg (sq_nonneg _) (by linarith)
  have e : exp (G' ^ 2 / (4 * (m - 1.7e-8))) ≤ 1 + 6.6e-8 := by
    have := (abs_le.1 (abs_exp_sub_one_le (x := G' ^ 2 / (4 * (m - 1.7e-8))) (by rw [abs_of_nonneg y0]; linarith))).2
    rw [abs_of_nonneg y0] at this; linarith
  have s : dev (m - 1.7e-8) ≤ (1 + 1.5e-7) * dev (m + 1.7e-8) := by
    refine sqrt_le_iff.2 ⟨by unfold dev; positivity, ?_⟩
    rw [mul_pow, dev, sq_sqrt (by positivity), mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have d0 : 0 ≤ dev (m + 1.7e-8) := sqrt_nonneg _
  have := mul_le_mul e s (sqrt_nonneg _) (by norm_num)
  rw [← mul_assoc, ← mul_div_assoc, div_le_div_iff₀ (by norm_num) (by norm_num)]
  linarith
end Graupel.Proof.Gamma
