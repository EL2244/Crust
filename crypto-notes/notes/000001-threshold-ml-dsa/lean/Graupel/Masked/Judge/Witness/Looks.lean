import Graupel.Masked.Judge.Proof.Fits
/-! # Judges that meet the bounds of Theorem 1, and judges outside its premises -/
namespace Graupel.Masked.Judge.Witness
open Set Real

theorem best_gap {σ0 σx a : ℝ} (h0 : 0 < σ0) (hx : σ0 < σx) (ha : 0 < a) (t : ℝ) : ∃ (σi : ℝ) (J : Test ℝ), σ0 < σi ∧ J.Hides σi σ0 ∧
    J.struck σi σx 0 = tail t ∧ J.struck σi σx a = tail (t - a * √(1 / (4 * σ0 ^ 2) + 1 / 4 / σx ^ 2)) := by
  have x0 : 0 < σx := h0.trans hx
  have d : 0 < σx ^ 2 - σ0 ^ 2 := by nlinarith
  have e1 : √(2 * σ0 ^ 2 * σx ^ 2 / (σ0 ^ 2 + σx ^ 2)) ^ 2 = 2 * σ0 ^ 2 * σx ^ 2 / (σ0 ^ 2 + σx ^ 2) := sq_sqrt (by positivity)
  have e2 : √(2 * σ0 ^ 2 * σx ^ 2 / (σx ^ 2 - σ0 ^ 2)) ^ 2 = 2 * σ0 ^ 2 * σx ^ 2 / (σx ^ 2 - σ0 ^ 2) := sq_sqrt (by positivity)
  have g : gap √(2 * σ0 ^ 2 * σx ^ 2 / (σ0 ^ 2 + σx ^ 2)) σ0 σx a = a * √(1 / (4 * σ0 ^ 2) + 1 / 4 / σx ^ 2) := by
    rw [gap, e1, ← sqrt_sq ha.le, ← sqrt_mul (sq_nonneg a), sqrt_sq ha.le]
    congr 1; field_simp; ring
  obtain ⟨J, a1, a2, a3⟩ := best (s := √(2 * σ0 ^ 2 * σx ^ 2 / (σx ^ 2 - σ0 ^ 2))) (σi := √(2 * σ0 ^ 2 * σx ^ 2 / (σ0 ^ 2 + σx ^ 2)))
    (σ0 := σ0) σx a t (by positivity) (by positivity) (by rw [e1, e2]; field_simp; ring) (by rw [g]; positivity)
  refine ⟨_, J, lt_sqrt_of_sq_lt ?_, a1, a2, g ▸ a3⟩
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [mul_pos (pow_pos h0 2) d]

theorem part_lt (nh : ℕ) (hn : 1 ≤ nh) : 0 < sigma / √nh ∧ sigma / √nh < sigmaX := by
  have n : (1 : ℝ) ≤ √nh := one_le_sqrt.2 (by exact_mod_cast hn)
  have s := sigma_pos
  exact ⟨by positivity, (div_le_self s.le n).trans_lt (by norm_num [sigma, sigmaX])⟩

/-- At the widths `sigma` and `sigmaX` some judge meets the premises of the first claim, with the variance `σ² / n_h` of a wider dither hidden,
and meets the sharper bound with equality. -/
theorem attained (nh : ℕ) (a ε : ℝ) (hn : 1 ≤ nh) (ha : 0 < a) (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ (σi : ℝ) (J : Test ℝ), sigma / √nh < σi ∧ J.Hides σi (sigma / √nh) ∧ J.struck σi sigmaX 0 = ε ∧
      J.struck σi sigmaX a = tail (tailInv ε - |a| * √(nh / (4 * sigma ^ 2) + 1 / 4 / sigmaX ^ 2)) := by
  obtain ⟨σi, J, a0, a1, a2, a3⟩ := best_gap (part_lt nh hn).1 (part_lt nh hn).2 ha (tailInv ε)
  have n : (0 : ℝ) < nh := by exact_mod_cast hn
  refine ⟨σi, J, a0, a1, a2.trans (tail_tailInv h0 h1), a3.trans ?_⟩
  rw [abs_of_pos ha, div_pow, sq_sqrt n.le]
  congr 5
  have := sigma_pos
  field_simp

/-- The term for the nonce cannot be cut further, and so cannot be dropped. -/
theorem quarter (c : ℝ) (hc : c < 1 / 4) : ¬Looks c := fun h => by
  obtain ⟨σi, J, -, a1, a2, a3⟩ := attained 1 1 (1 / 2) le_rfl one_pos (by norm_num) (by norm_num)
  have := h ℝ J sigma σi _ sigmaX 1 (1 / 2) 1 sigma_pos (by norm_num [sigmaX]) le_rfl (by norm_num) (by norm_num) a1 (by simp) a2.le
  rw [a3, tail_strictAnti.le_iff_ge, abs_one, one_mul, one_mul] at this
  have s := sigma_pos
  have x : 0 < sigmaX := by norm_num [sigmaX]
  have l : c / sigmaX ^ 2 < 1 / 4 / sigmaX ^ 2 := div_lt_div_of_pos_right hc (by positivity)
  refine not_lt.2 ((sub_le_sub_iff_left _).1 this) ((sqrt_lt_sqrt_iff_of_pos (by positivity)).2 ?_)
  linarith

theorem shift_lt (nh : ℕ) (hn : 1 ≤ nh) : √(nh / (4 * sigma ^ 2) + 1 / sigmaX ^ 2) < √nh / sigma := by
  have n : (1 : ℝ) ≤ nh := by exact_mod_cast hn
  have s := sigma_pos
  rw [sqrt_lt' (by positivity), div_pow, sq_sqrt (by positivity), sigma, sigmaX]
  have : (1 : ℝ) / 86354.6 ^ 2 < 1 / (4 * 7887.62 ^ 2) := by norm_num
  have e : (nh : ℝ) / 7887.62 ^ 2 = 4 * nh * (1 / (4 * 7887.62 ^ 2)) := by ring
  rw [e, div_eq_mul_one_div]
  nlinarith

/-- A judge that sees a dither of variance `σ² / n_h` meets the last bound with equality, and it breaks the first. -/
theorem sees_dither (nh : ℕ) (a ε : ℝ) (hn : 1 ≤ nh) (ha : 0 < a) (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ J : Test ℝ, J.struck (sigma / √nh) sigmaX 0 = ε ∧ J.struck (sigma / √nh) sigmaX a = tail (tailInv ε - |a| * √nh / sigma) ∧
      tail (tailInv ε - |a| * √(nh / (4 * sigma ^ 2) + 1 / sigmaX ^ 2)) < J.struck (sigma / √nh) sigmaX a := by
  obtain ⟨J, st⟩ := whole (part_lt nh hn).1 sigmaX (tailInv ε)
  rw [abs_of_pos ha]
  refine ⟨J, by rw [st, zero_div, sub_zero, tail_tailInv h0 h1], by rw [st, div_div_eq_mul_div], ?_⟩
  rw [st, div_div_eq_mul_div, mul_div_assoc]
  exact tail_strictAnti (sub_lt_sub_left (mul_lt_mul_of_pos_left (shift_lt nh hn) ha) _)

/-- A judge that leaves a normal part of a quarter of the variance hidden breaks the first bound. -/
theorem thin_cover (nh : ℕ) (a ε : ℝ) (hn : 1 ≤ nh) (ha : 0 < a) (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ (σi : ℝ) (J : Test ℝ), J.Hides σi (sigma / √nh / 2) ∧ J.struck σi sigmaX 0 = ε ∧
      tail (tailInv ε - |a| * √(nh / (4 * sigma ^ 2) + 1 / sigmaX ^ 2)) < J.struck σi sigmaX a := by
  obtain ⟨J, hides, st⟩ := half (σ0 := sigma / √nh / 2) (half_pos (part_lt nh hn).1) sigmaX (tailInv ε)
  rw [abs_of_pos ha]
  refine ⟨_, J, hides, by rw [st, zero_div, sub_zero, tail_tailInv h0 h1], ?_⟩
  rw [st, mul_div_cancel₀ _ two_ne_zero, div_div_eq_mul_div, mul_div_assoc]
  exact tail_strictAnti (sub_lt_sub_left (mul_lt_mul_of_pos_left (shift_lt nh hn) ha) _)

end Graupel.Masked.Judge.Witness
