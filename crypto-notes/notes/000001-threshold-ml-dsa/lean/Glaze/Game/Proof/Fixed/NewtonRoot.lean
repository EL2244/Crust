import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Newton's steps with errors, at one root -/
namespace Glaze.Game.Fixed.Newton
variable {m s r d e : ℝ} {δ x y p q w : ℂ}

theorem size_le (h : ‖x - 1‖ ≤ r) : ‖x‖ ≤ 1 + r := (norm_le_insert' x 1).trans (by rw [norm_one]; linarith)

theorem relative (m0 : 0 < m) (x : ℂ) : ∃ δ : ℂ, x = m * (1 + δ) ∧ m * ‖δ‖ = ‖x - m‖ := by
  have m' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 m0.ne'
  refine ⟨(x - m) / m, by field_simp; ring, ?_⟩
  rw [norm_div, Complex.norm_of_nonneg m0.le, mul_div_cancel₀ _ m0.ne']

theorem start_near {m' : ℝ} (m0 : 0 < m') (h : |m - m'| ≤ 2⁻¹ ^ 22 * m') (hx : ‖m' * x - 1‖ ≤ 2⁻¹ ^ 21) : ‖m * x - 1‖ ≤ 2⁻¹ ^ 20 := by
  obtain ⟨δ, a, b⟩ := relative m0 m
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at b
  have c : ‖δ‖ ≤ 2⁻¹ ^ 22 := le_of_mul_le_mul_left (by linarith) m0
  rw [a, show m' * (1 + δ) * x - 1 = m' * x - 1 + m' * x * δ by ring]
  exact (norm_add_le_of_le hx (norm_mul_le_of_le (size_le hx) c)).trans (by norm_num)

/-- One step toward the inverse of `m (1 + δ)`. -/
theorem inv_step (m0 : 0 ≤ m) (m2 : m ≤ 2) (hd : ‖δ‖ ≤ d) (hx : ‖m * x - 1‖ ≤ r) (hp : ‖p - m * (1 + δ) * x‖ ≤ e)
    (hy : ‖y - x * (2 - p)‖ ≤ e) : ‖m * y - 1‖ ≤ 2 * e + r * r + (1 + r) * e + (1 + r) * (1 + r) * d := by
  have u := size_le hx
  rw [show m * y - 1 = m * (y - x * (2 - p)) - (m * x - 1) * (m * x - 1) - m * x * (p - m * (1 + δ) * x) - m * x * (m * x) * δ by ring]
  exact norm_sub_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le (norm_mul_le_of_le ((Complex.norm_of_nonneg m0).trans_le m2) hy)
    (norm_mul_le_of_le hx hx)) (norm_mul_le_of_le u hp)) (norm_mul_le_of_le (norm_mul_le_of_le u u) hd)

/-- One step toward the inverse root of `s² (1 + δ)`. -/
theorem root_step (s0 : 0 ≤ s) (s1 : s ≤ 1) (hd : ‖δ‖ ≤ 2⁻¹ ^ 61) (hr : r ≤ 2⁻¹ ^ 20) (hx : ‖s * x - 1‖ ≤ r)
    (hp : ‖p - x * x‖ ≤ 2⁻¹ ^ 81) (hq : ‖q - (s ^ 2 : ℝ) * (1 + δ) * p‖ ≤ 2⁻¹ ^ 81) (hw : ‖w - x * (3 - q)‖ ≤ 2⁻¹ ^ 81)
    (hy : ‖y - 2⁻¹ * w‖ ≤ 2⁻¹ ^ 81) : ‖s * y - 1 + 2⁻¹ * δ‖ ≤ 2 * (r * r) + 7 * 2⁻¹ ^ 81 := by
  have u : ‖s * x‖ ≤ 1.1 := (size_le (hx.trans hr)).trans (by norm_num)
  have t : ‖(s : ℂ)‖ ≤ 1 := (Complex.norm_of_nonneg s0).trans_le s1
  have h : ‖(2⁻¹ : ℂ)‖ ≤ 2⁻¹ := by norm_num
  have o : ‖(1 : ℂ)‖ ≤ 1 := norm_one.le
  rw [show s * y - 1 + 2⁻¹ * δ = s * (y - 2⁻¹ * w) + 2⁻¹ * (s * (w - x * (3 - q))) -
    (s * x - 1) * (s * x - 1) * (1 + 2⁻¹ * (s * x)) - (s * x - 1) * (s * x * (s * x) + s * x + 1) * (2⁻¹ * δ) -
    2⁻¹ * (s * x) * (s * s * (1 + δ) * (p - x * x) + (q - (s ^ 2 : ℝ) * (1 + δ) * p)) by push_cast; ring]
  refine (norm_sub_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le (norm_add_le_of_le (norm_mul_le_of_le t hy)
    (norm_mul_le_of_le h (norm_mul_le_of_le t hw))) (norm_mul_le_of_le (norm_mul_le_of_le hx hx)
    (norm_add_le_of_le o (norm_mul_le_of_le h u)))) (norm_mul_le_of_le (norm_mul_le_of_le (hx.trans hr) (norm_add_le_of_le
    (norm_add_le_of_le (norm_mul_le_of_le u u) u) o)) (norm_mul_le_of_le h hd))) (norm_mul_le_of_le (norm_mul_le_of_le h u)
    (norm_add_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le t t) (norm_add_le_of_le o hd)) hp) hq))).trans ?_
  linarith [mul_self_nonneg r]

/-- The root itself carries half of the error of its square. -/
theorem root_last (s0 : 0 ≤ s) (s1 : s ≤ 1) (hd : ‖δ‖ ≤ 2⁻¹ ^ 61) (hs : s * ‖δ‖ ≤ d) (hx : ‖s * x - 1 + 2⁻¹ * δ‖ ≤ 71 * 2⁻¹ ^ 81)
    (hy : ‖y - (s ^ 2 : ℝ) * (1 + δ) * x‖ ≤ 2⁻¹ ^ 81) : ‖1 - -y - (1 + s : ℝ)‖ ≤ d / 2 + 74 * 2⁻¹ ^ 81 := by
  have t : ‖(s : ℂ)‖ ≤ 1 := (Complex.norm_of_nonneg s0).trans_le s1
  have h : ‖(2⁻¹ : ℂ)‖ ≤ 2⁻¹ := by norm_num
  have a : ‖s * δ‖ ≤ d := by rwa [norm_mul, Complex.norm_of_nonneg s0]
  rw [show 1 - -y - (1 + s : ℝ) = y - (s ^ 2 : ℝ) * (1 + δ) * x + s * (s * x - 1 + 2⁻¹ * δ) * (1 + δ) + 2⁻¹ * (s * δ) -
    2⁻¹ * s * δ * δ by push_cast; ring]
  refine (norm_sub_le_of_le (norm_add_le_of_le (norm_add_le_of_le hy (norm_mul_le_of_le (norm_mul_le_of_le t hx)
    (norm_add_le_of_le norm_one.le hd))) (norm_mul_le_of_le h a))
    (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le h t) hd) hd)).trans ?_
  linarith

/-- A rounded product of two values, each near its inverse scale. -/
theorem product {m' r' : ℝ} (m0 : 0 ≤ m * m') (m2 : m * m' ≤ d) (hx : ‖m * x - 1‖ ≤ r) (hy : ‖m' * y - 1‖ ≤ r') (hp : ‖p - x * y‖ ≤ e) :
    ‖(m * m' : ℝ) * p - 1‖ ≤ d * e + r + (1 + r) * r' := by
  rw [show (m * m' : ℝ) * p - 1 = (m * m' : ℝ) * (p - x * y) + (m * x - 1) + m * x * (m' * y - 1) by push_cast; ring]
  exact norm_add_le_of_le (norm_add_le_of_le (norm_mul_le_of_le ((Complex.norm_of_nonneg m0).trans_le m2) hp) hx)
    (norm_mul_le_of_le (size_le hx) hy)

/-- `1 - Γ κ⁻²`, where the error of `Γ` grows by `κ⁻²`. -/
theorem rest_near {l : ℝ} (m0 : 2⁻¹ ^ 10 ≤ m) (l0 : 0 ≤ l) (l1 : l ≤ m ^ 2) (hx : ‖x - l‖ ≤ 2⁻¹ ^ 87)
    (hy : ‖(m * m : ℝ) * y - 1‖ ≤ 28 * 2⁻¹ ^ 81) (hp : ‖p - x * y‖ ≤ 2⁻¹ ^ 81) : ‖1 - p - (1 - l / m ^ 2 : ℝ)‖ ≤ 16414 * 2⁻¹ ^ 81 := by
  have mp : 0 < m := lt_of_lt_of_le (by positivity) m0
  have m' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 mp.ne'
  have a : ‖((l / m ^ 2 : ℝ) : ℂ)‖ ≤ 1 := (Complex.norm_of_nonneg (by positivity)).trans_le (div_le_one_of_le₀ l1 (sq_nonneg _))
  have b : ‖((1 / m ^ 2 : ℝ) : ℂ)‖ ≤ 2 ^ 20 := (Complex.norm_of_nonneg (by positivity)).trans_le
    ((one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) m0 2)).trans (by norm_num))
  rw [show 1 - p - (1 - l / m ^ 2 : ℝ) = (l / m ^ 2 : ℝ) * -((m * m : ℝ) * y - 1) - (p - x * y) -
    (x - l) * (1 / m ^ 2 : ℝ) * ((m * m : ℝ) * y) by push_cast; field_simp; ring]
  exact (norm_sub_le_of_le (norm_sub_le_of_le (norm_mul_le_of_le a ((norm_neg _).trans_le hy)) hp)
    (norm_mul_le_of_le (norm_mul_le_of_le hx b) (size_le hy))).trans (by norm_num)

end Glaze.Game.Fixed.Newton
