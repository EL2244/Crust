import Rejected.NumericSin
open Finset Real
namespace Rejected
namespace Numeric

/-- Convexity of 1 / sin on (0, π/2], for two pairs with the same midpoint. -/
theorem inv_sin_pair (m h H : ℝ) (h1 : |h| ≤ H) (h2 : H < m) (h3 : m + H ≤ π / 2) :
    1 / sin (m - h) + 1 / sin (m + h) ≤ 1 / sin (m - H) + 1 / sin (m + H) := by
  have hp := pi_pos
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  have hH : 0 ≤ H := le_trans (abs_nonneg _) h1
  have pos : ∀ y, 0 < y → y ≤ π / 2 → 0 < sin y := fun y a b => sin_pos_of_pos_of_lt_pi a (by linarith)
  have key : ∀ y, |y| ≤ H → 0 < cos y ^ 2 - cos m ^ 2 ∧
      1 / sin (m - y) + 1 / sin (m + y) = 2 * sin m * (cos y / (cos y ^ 2 - cos m ^ 2)) := by
    intro y hy
    obtain ⟨b1, b2⟩ := abs_le.1 hy
    have p1 := pos (m - y) (by linarith) (by linarith)
    have p2 := pos (m + y) (by linarith) (by linarith)
    have e1 : sin (m - y) * sin (m + y) = cos y ^ 2 - cos m ^ 2 := by
      rw [sin_sub, sin_add]
      have s1 := sin_sq_add_cos_sq m
      have s2 := sin_sq_add_cos_sq y
      linear_combination (cos y ^ 2) * s1 - (cos m ^ 2) * s2
    have e2 : sin (m + y) + sin (m - y) = 2 * sin m * cos y := by rw [sin_sub, sin_add]; ring
    refine ⟨e1 ▸ mul_pos p1 p2, ?_⟩
    rw [div_add_div _ _ p1.ne' p2.ne', one_mul, mul_one, e1, e2, mul_div_assoc]
  obtain ⟨k1, k2⟩ := key h h1
  obtain ⟨k3, k4⟩ := key H (by rw [abs_of_nonneg hH])
  rw [k2, k4]
  have c1 : cos H ≤ cos h := by
    rw [← cos_abs h]; exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h1
  have c2 : 0 ≤ cos H := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have sm := pos m (by linarith) (by linarith)
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [div_le_div_iff₀ k1 k3]
  generalize cos h = u at *
  generalize cos H = v at *
  generalize cos m = k at *
  have d := sub_nonneg.2 c1
  nlinarith [mul_nonneg (mul_nonneg (le_trans c2 c1) c2) d, mul_nonneg (sq_nonneg k) d]

noncomputable def f (t : ℕ) : ℝ := 1 / sin (π * t / (q : ℕ))

theorem f_pair (X n i : ℕ) (hX : 1 ≤ X) (hi : i ≤ n) (hZ : X + n ≤ 4190208) :
    f (X + i) + f (X + (n - i)) ≤ f X + f (X + n) := by
  have hq : ((q : ℕ) : ℝ) = 8380417 := by rw [q_val]; norm_num
  have hp := pi_pos
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hZ' : (X : ℝ) + n ≤ 4190208 := by exact_mod_cast hZ
  have c : (0 : ℝ) < π / 8380417 := by positivity
  have := inv_sin_pair (π / 8380417 * (X + n / 2)) (π / 8380417 * (n / 2 - i)) (π / 8380417 * (n / 2))
    (by rw [abs_le, ← mul_neg]
        exact ⟨mul_le_mul_of_nonneg_left (by linarith) c.le, mul_le_mul_of_nonneg_left (by linarith) c.le⟩)
    (mul_lt_mul_of_pos_left (by linarith) c)
    (by rw [← mul_add]
        refine le_trans (mul_le_mul_of_nonneg_left (show (X : ℝ) + n / 2 + n / 2 ≤ 8380417 / 2 by linarith) c.le) ?_
        apply le_of_eq; field_simp)
  unfold f
  rw [hq]
  push_cast [Nat.cast_sub hi]
  convert this using 4 <;> ring

theorem trapezoid (X Y : ℕ) (hX : 1 ≤ X) (hXY : X < Y) (hY : Y ≤ 4190209) :
    2 * ∑ t ∈ Ico X Y, f t ≤ ((Y - X : ℕ) : ℝ) * (f X + f (Y - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, Y = X + n + 1 := ⟨Y - X - 1, by omega⟩
  rw [sum_Ico_eq_sum_range, show X + n + 1 - X = n + 1 by omega, show X + n + 1 - 1 = X + n by omega, two_mul]
  nth_rewrite 2 [← sum_range_reflect]
  rw [← sum_add_distrib]
  refine le_trans (sum_le_card_nsmul _ _ (f X + f (X + n)) fun i hi => ?_) ?_
  · have := mem_range.1 hi
    rw [show n + 1 - 1 - i = n - i by omega]
    exact f_pair X n i hX (by omega) (by omega)
  · rw [card_range, nsmul_eq_mul]

end Numeric
end Rejected
