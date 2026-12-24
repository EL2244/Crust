import Common.Smoothing.Proof.Image
import Common.Tools.GaussMass
import Common.Tools.Ring
-- After `Common.Smoothing.Witness.Narrow`, at the constants of ML-DSA-65. The two controls are stated anew.
/-! # Even cosets can fail: controls on the widths and on the matrix

`GoodMatrices` gives most matrices even cosets from the widths `√32 · 1183` and 1183 on. At 1083 in place of 1183 no matrix has them, so
the pair lies within a factor 1.093 of what is necessary in this proportion. At the widths in use the set of bad matrices is not empty. -/
namespace JointTest.Witness
open Common Common.Smoothing Real
open scoped ENNReal
set_option exponentiation.threshold 5000

/-- A control on the widths. No matrix has even cosets from `√32 · 1083` and 1083 on, even with the error one half. -/
def Narrow : Prop := ∀ A, ¬ Even (1 / 2) (√32 * 1083) 1083 A
/-- A control on the matrix. The zero matrix has no even cosets from `√32 · 1183` and 1183 on, even with the error one half. -/
def ZeroFails : Prop := ¬ Even (1 / 2) (√32 * 1183) 1183 0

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
theorem img0 (A : Common.Mat) : image A 0 = 0 := by
  funext c; simp [image, modq_zero, Mat.app, ringMul]
theorem not_smooths {s1 s2 m : ℝ} {A : Common.Mat} (h2 : ENNReal.ofReal m ≤ (gauss₂ s1 s2).map (image A) 0)
    (big : 3 * ((q : ℝ) ^ 1536)⁻¹ < m) : ¬ Smooths (1 / 2) s1 s2 A := fun h => by
  have h4 := h2.trans ((h.gauss₂ le_rfl le_rfl).1 0)
  rw [unif_vec, ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  norm_num at h4 big
  linarith
theorem narrow_at {s1 s2 : ℝ} (c1 c2 : ℕ) (a1 : 3 ≤ s1) (a2 : 3 ≤ s2) (b1 : s1 * 2.5067 ≤ c1) (b2 : s2 * 2.5067 ≤ c2)
    (big : 3 * (c1 ^ 1280 * c2 ^ 1536) < q ^ 1536) (A : Common.Mat) : ¬ Smooths (1 / 2) s1 s2 A := by
  have p1 : (0 : ℝ) < c1 := by linarith
  have p2 : (0 : ℝ) < c2 := by linarith
  refine not_smooths (m := (1 / c1) ^ 1280 * (1 / c2) ^ 1536) (le_trans ?_ (?_ : gauss₂ s1 s2 0 ≤ _)) ?_
  · rw [Gauss.gauss₂_apply, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity)]
    simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul' (pow_le_pow_left' (le_mass_zero a1 b1) _) (pow_le_pow_left' (le_mass_zero a2 b2) _)
  · rw [← mean_ind_eq, ← mean_ind_eq, mean_map]
    exact mean_ind_mono _ fun x _ hx => by rw [hx, img0]
  · have : (3 : ℝ) * (c1 ^ 1280 * c2 ^ 1536) < q ^ 1536 := by exact_mod_cast big
    rw [one_div, one_div, inv_pow, inv_pow, ← mul_inv, ← div_eq_mul_inv, ← one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
theorem narrow_smooths (A : Common.Mat) : ¬ Smooths (1 / 2) 6127 1083 A :=
  narrow_at 15359 2715 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) A
theorem even_mono {ε ε' a b a' b' : ℝ} {A : Common.Mat} (he : ε ≤ ε') (ha : a ≤ a') (hb : b ≤ b') (h : Even ε a b A) :
    Even ε' a' b' A := fun w u h1 h2 t => (h w u (fun i => ha.trans (h1 i)) (fun i => hb.trans (h2 i)) t).trans he
theorem sqrt32 : √32 ≤ (5.6569 : ℝ) := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
theorem narrow : Narrow := fun A h =>
  narrow_smooths A (even_smooths _ _ _ A (by norm_num) (by norm_num) (by norm_num)
    (even_mono le_rfl (by nlinarith [sqrt32]) le_rfl h))
theorem zero_smooths : ¬ Smooths (1 / 2) 1000000 1000000 0 := by
  refine not_smooths (m := (1 / (2506700 : ℕ)) ^ 1536) ?_ ?_
  · have z (x : Pair) (hx : x.2 = 0) : image 0 x = 0 := by
      funext c; simp [image, hx, modq_zero, Mat.app, ringMul]
    rw [← mean_ind_eq, mean_map]
    refine le_trans ?_ (mean_ind_mono (E := fun x : Pair => x.2 = 0) _ fun x _ hx => z x hx)
    rw [Gauss.mean_gauss₂]
    simp only [mean_const, mean_ind_eq, each_apply]
    rw [ENNReal.ofReal_pow (by positivity)]
    simp only [Pi.zero_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left' (le_mass_zero (by norm_num) (by norm_num)) _
  · have big : 3 * 2506700 ^ 1536 < q ^ 1536 := by decide +kernel
    have : (3 : ℝ) * ((2506700 : ℕ) : ℝ) ^ 1536 < q ^ 1536 := by exact_mod_cast big
    have q0 : (0 : ℝ) < (q : ℝ) ^ 1536 := by unfold q; positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv, ← one_div, div_lt_div_iff₀ q0 (by positivity)]
    linarith
theorem zeroFails : ZeroFails := fun h =>
  zero_smooths (even_smooths _ _ _ 0 (by norm_num) (by norm_num) (by norm_num)
    (even_mono le_rfl (by nlinarith [sqrt32]) (by norm_num) h))

end JointTest.Witness
