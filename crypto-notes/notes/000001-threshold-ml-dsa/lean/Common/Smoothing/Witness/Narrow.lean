import Common.Smoothing.Proof.Image
import Common.Tools.GaussMass
import Common.Tools.Ring
/-! # Narrow Gaussians and the zero matrix are not smoothed -/
namespace Common.Smoothing
open Real
open scoped ENNReal
set_option exponentiation.threshold 3000

theorem le_mass_zero {s c : ℝ} (hs : 3 ≤ s) (hc : s * 2.5067 ≤ c) : (.ofReal (1 / c) : ℝ≥0∞) ≤ gauss s 0 0 := by
  have s0 : 0 < s := by linarith
  rw [Gauss.gauss_apply s0.ne']
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : Gauss.delta s ≤ 1 / 2 ^ 20 := (Gauss.delta_antitone (by norm_num) hs).trans (Gauss.delta_three_le.trans (by
    rw [one_div, ← rpow_natCast, ← rpow_neg zero_le_two]
    exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)))
  have h3 : √(2 * π) ≤ 2.50663 := sqrt_le_iff.2 ⟨by norm_num, by linarith [pi_lt_d6]⟩
  have h4 := Gauss.delta_nonneg s
  have h5 : Gauss.theta s 0 ≤ c := by
    rw [Gauss.theta_zero_eq s0, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ s0.le) hc
    exact (mul_le_mul h3 (add_le_add_right h2 1) (by linarith) (by norm_num)).trans (by norm_num)
  simp only [Gauss.rho, Int.cast_zero, sub_zero]
  norm_num
  exact inv_anti₀ (Gauss.theta_pos s0 0) h5
/-- A matrix fails if the value 0 has more than three times its share. -/
theorem not_smooths {s1 s2 m : ℝ} {A : Mat} (h2 : ENNReal.ofReal m ≤ (gauss₂ s1 s2).map (image A) 0)
    (big : 3 * ((q : ℝ) ^ 1536)⁻¹ < m) : ¬ Smooths (1 / 2) s1 s2 A := fun h => by
  have h4 := h2.trans ((h.gauss₂ le_rfl le_rfl).1 0)
  rw [unif_vec, ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  norm_num at h4 big
  linarith
theorem narrow_at {s1 s2 : ℝ} (c1 c2 : ℕ) (a1 : 3 ≤ s1) (a2 : 3 ≤ s2) (b1 : s1 * 2.5067 ≤ c1) (b2 : s2 * 2.5067 ≤ c2)
    (big : 3 * (c1 ^ 1280 * c2 ^ 1536) < q ^ 1536) (A : Mat) : ¬ Smooths (1 / 2) s1 s2 A := by
  have p1 : (0 : ℝ) < c1 := by linarith
  have p2 : (0 : ℝ) < c2 := by linarith
  refine not_smooths (m := (1 / c1) ^ 1280 * (1 / c2) ^ 1536) (le_trans ?_ (?_ : gauss₂ s1 s2 0 ≤ _)) ?_
  · rw [Gauss.gauss₂_apply, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity)]
    simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul' (pow_le_pow_left' (le_mass_zero a1 b1) _) (pow_le_pow_left' (le_mass_zero a2 b2) _)
  · rw [← mean_ind_eq, ← mean_ind_eq, mean_map]
    exact mean_ind_mono _ fun x _ hx => by rw [hx, image_zero]
  · have : (3 : ℝ) * (c1 ^ 1280 * c2 ^ 1536) < q ^ 1536 := by exact_mod_cast big
    rw [one_div, one_div, inv_pow, inv_pow, ← mul_inv, ← div_eq_mul_inv, ← one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
theorem narrow_fails : Narrow := by
  simp only [Narrow, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨narrow_at 22561 1956 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel),
    narrow_at 5966 5966 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel),
    narrow_at 2056 14414 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)⟩
theorem zero_fails : ZeroFails := by
  refine not_smooths (m := (1 / (17547 : ℕ)) ^ 1536) ?_ ?_
  · have z (x : Pair) (hx : x.2 = 0) : image 0 x = 0 := by
      funext c; simp [image, hx, modq_zero, Mat.app, ringMul]
    rw [← mean_ind_eq, mean_map]
    refine le_trans ?_ (mean_ind_mono (E := fun x : Pair => x.2 = 0) _ fun x _ hx => z x hx)
    rw [Gauss.mean_gauss₂]
    simp only [mean_const, mean_ind_eq, each_apply]
    rw [ENNReal.ofReal_pow (by positivity)]
    simp only [Pi.zero_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left' (le_mass_zero (by norm_num) (by norm_num)) _
  · have big : 3 * 17547 ^ 1536 < q ^ 1536 := by decide +kernel
    have : (3 : ℝ) * ((17547 : ℕ) : ℝ) ^ 1536 < q ^ 1536 := by exact_mod_cast big
    have q0 : (0 : ℝ) < (q : ℝ) ^ 1536 := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv, ← one_div, div_lt_div_iff₀ q0 (by positivity)]
    linarith

end Common.Smoothing
