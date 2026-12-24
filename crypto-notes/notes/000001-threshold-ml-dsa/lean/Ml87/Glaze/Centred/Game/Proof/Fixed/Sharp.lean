import Ml87.Glaze.Centred.Game.Proof.Fixed.CentreKey
-- A copy of `Glaze.Centred.Game.Proof.Fixed.Sharp` at the constants of ML-DSA-87.
/-! # The roundings of the exact values are sharp -/
noncomputable section
namespace Glaze.Game.Fixed
open Finset Real Common.Negacyclic Glaze.Proof Pingo.Scores.Fixed Centre

namespace Centre
theorem round_near (x : ℝ) {c : ℝ} (hc : 0 < c) : |(round (c * x) : ℝ) / c - x| ≤ (2 * c)⁻¹ := by
  rw [div_sub' hc.ne', abs_div, abs_of_pos hc, abs_sub_comm, mul_inv, ← div_eq_mul_inv, ← one_div]
  exact div_le_div_of_nonneg_right (abs_sub_round _) hc.le

theorem value_le {a : Elt} {b : ℝ} (h : ∀ t, |a t| ≤ b) (j : Fin 256) : ‖value a j‖ ≤ 256 * b :=
  (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ b fun t _ => by
    rw [norm_mul, norm_pow, norm_root, one_pow, mul_one, Complex.norm_real]; exact h t).trans_eq (by simp))

/-- An element rounded at 96 bits after the division by `D`, against its value at a root. -/
theorem rounded_near {a : Elt} {D m : ℝ} {j : Fin 256} (D0 : 0 < D) (D1 : D ≤ 2520) (m0 : 0 < m) (m1 : m ≤ 0.27) (h : value a j = (m⁻¹ : ℝ)) :
    ‖m * value (fun t => D * round (2 ^ 96 / D * a t) / 2 ^ 96) j - 1‖ ≤ 2⁻¹ ^ 77 := by
  have e : (1 : ℂ) = m * value a j := by rw [h, ← Complex.ofReal_mul, mul_inv_cancel₀ m0.ne', Complex.ofReal_one]
  rw [e, ← mul_sub, ← value_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg m0.le]
  refine (mul_le_mul m1 (value_le (b := 2520 / 2 ^ 97) (fun t => ?_) j) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have := round_near (a t) (show 0 < 2 ^ 96 / D by positivity)
  rw [div_div_eq_mul_div, mul_comm _ D] at this
  exact this.trans (by rw [← mul_div_assoc, inv_div]; exact div_le_div₀ (by norm_num) D1 (by norm_num) (by norm_num))
end Centre

theorem sharpExists : SharpExists := by
  intro ρ hρ
  obtain ⟨-, -, -, D0, D1, -⟩ := rows_var ρ hρ
  have D0 : (0 : ℝ) < ρ.D := by exact_mod_cast D0
  have D1 : (ρ.D : ℝ) ≤ 2520 := by exact_mod_cast D1
  choose! ι φ key using fun x κ (h : ρ.Passes x κ) => roots (Prem.inRange hρ) h.2 (len_mem hρ).2
  refine ⟨⟨fun x => round (2 ^ 80 * normalAt x), fun s u => round (2 ^ 64 * radiusAt s u), fun c v =>
    let f : ℝ := c / 2 ^ 64 - ⌊(c / 2 ^ 64 + 1 / 2 : ℝ)⌋; round (2 ^ 64 * exp ((2 * v * f - f ^ 2 - 224) / 512)),
    fun x κ t => round (2 ^ 96 / ρ.D * ι x κ t), fun x κ t => round (2 ^ 96 / ρ.D * φ x κ t)⟩,
    fun x _ => (round_near _ (by positivity)).trans (by norm_num), fun s _ u => (round_near _ (by positivity)).trans (by norm_num),
    fun c v hv => ?_, fun x κ h j => ?_⟩
  · intro f
    have f1 := Int.floor_le (c / 2 ^ 64 + 1 / 2 : ℝ)
    have f2 := Int.lt_floor_add_one (c / 2 ^ 64 + 1 / 2 : ℝ)
    have f3 : |f| ≤ 1 / 2 := abs_le.2 ⟨by simp only [f]; linarith, by simp only [f]; linarith⟩
    have v1 : |(v : ℝ)| ≤ 224 := by exact_mod_cast hv
    have p1 : |v * f| ≤ 224 * (1 / 2) := (abs_mul _ _).trans_le (mul_le_mul v1 f3 (abs_nonneg _) (by norm_num))
    have p2 : f ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (abs_le.1 f3).1 (abs_le.1 f3).2
    have low : 1 / 4 ≤ exp ((2 * v * f - f ^ 2 - 224) / 512) :=
      (le_trans (by norm_num) exp_neg_one_gt_d9.le).trans (exp_le_exp.2 (by linarith [(abs_le.1 p1).1]))
    have near := round_near (exp ((2 * v * f - f ^ 2 - 224) / 512)) (show (0 : ℝ) < 2 ^ 64 by positivity)
    have last : (2⁻¹ : ℝ) ^ 63 ≤ 2 ^ (-62.7 : ℝ) := by
      rw [inv_pow, ← rpow_natCast, ← rpow_neg zero_le_two]; exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    refine le_trans ?_ last
    show |(round (2 ^ 64 * exp ((2 * v * f - f ^ 2 - 224) / 512)) : ℝ) / 2 ^ 64 / exp ((2 * v * f - f ^ 2 - 224) / 512) - 1| ≤ _
    rw [div_sub_one (exp_pos _).ne', abs_div, abs_of_pos (exp_pos _)]
    exact (div_le_div₀ (by positivity) near (by norm_num) low).trans (by norm_num)
  · obtain ⟨k, e, k0, k1, l, a, b⟩ := (key x κ h).2.2 j
    have kp : 0 < k := lt_of_lt_of_le (by positivity) k0
    intro K k'
    obtain rfl : k' = k := (congrArg Complex.re e).trans (Complex.ofReal_re k)
    have s1 : √(1 - K.load j / k' ^ 2) ≤ 1 := sqrt_le_one.2 (sub_le_self _ (div_nonneg (load_nonneg _ j) (sq_nonneg _)))
    exact ⟨rounded_near D0 D1 kp k1 a, (rounded_near D0 D1 (by positivity)
      ((mul_le_mul (pow_le_pow_left₀ kp.le k1 2) (add_le_add le_rfl s1) (by positivity) (by norm_num)).trans (by norm_num)) b).trans (by norm_num)⟩

end Glaze.Game.Fixed
