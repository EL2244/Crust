import Mathlib
/-! # The best choice of the free number t -/
namespace Quantum.Reset
/-- A bound a <= u t + v/t for all t gives a <= 2 sqrt (u v). -/
theorem le_of_all_t {a u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : ∀ t > 0, a ≤ u * t + v / t) : a ≤ 2 * √(u * v) := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨δ, hδ, hs⟩ : ∃ δ > 0, δ * (√u + √v) + δ ^ 2 ≤ η / 2 ∧ δ ≤ 1 := by
    have p : 0 < √u + √v + 1 := by positivity
    refine ⟨min 1 (η / 2 / (√u + √v + 1)), by positivity, ?_, min_le_left _ _⟩
    set δ := min 1 (η / 2 / (√u + √v + 1))
    have h1 : δ ≤ 1 := min_le_left _ _
    have h0 : 0 < δ := by positivity
    have h2 : δ * (√u + √v + 1) ≤ η / 2 := (le_div_iff₀ p).1 (min_le_right _ _)
    nlinarith
  have su := Real.sqrt_nonneg u; have sv := Real.sqrt_nonneg v
  have eu := Real.sq_sqrt hu; have ev := Real.sq_sqrt hv
  have a1 : 0 < √u + δ := by linarith
  have a2 : 0 < √v + δ := by linarith
  have k := h ((√v + δ) / (√u + δ)) (by positivity)
  have b1 : u * ((√v + δ) / (√u + δ)) ≤ (√u + δ) * (√v + δ) := by
    rw [← mul_div_assoc, div_le_iff₀ a1]; nlinarith [mul_nonneg su hδ.le]
  have b2 : v / ((√v + δ) / (√u + δ)) ≤ (√u + δ) * (√v + δ) := by
    rw [div_div_eq_mul_div, div_le_iff₀ a2]; nlinarith [mul_nonneg sv hδ.le]
  rw [Real.sqrt_mul hu]
  nlinarith [hs.1]
theorem with_count {a b m c : ℝ} (hm : 0 ≤ m) (hc : 0 ≤ c) (h : ∀ t > 0, a ≤ b + m * t / 2 + c * (1 / (2 * t) + 1 / 2)) :
    a - b ≤ √(m * c) + c / 2 := by
  have := le_of_all_t (a := a - b - c / 2) (u := m / 2) (v := c / 2) (by positivity) (by positivity) fun t ht => by
    have e : c * (1 / (2 * t) + 1 / 2) = c / 2 / t + c / 2 := by field_simp
    have := h t ht; rw [e] at this; linarith
  have e : √(m / 2 * (c / 2)) = √(m * c) / 2 := by
    rw [show m / 2 * (c / 2) = m * c / 2 ^ 2 by ring, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]
  rw [e] at this; linarith
theorem no_count {a b c : ℝ} (hc : 0 ≤ c) (h : ∀ t > 0, a ≤ b + t + c * (1 / (4 * t) + 2)) : a - b ≤ √c + 2 * c := by
  have := le_of_all_t (a := a - b - 2 * c) (u := 1) (v := c / 4) (by positivity) (by positivity) fun t ht => by
    have e : c * (1 / (4 * t) + 2) = c / 4 / t + 2 * c := by field_simp
    have := h t ht; rw [e] at this; linarith
  have e : √(1 * (c / 4)) = √c / 2 := by
    rw [show 1 * (c / 4) = c / 2 ^ 2 by ring, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]
  rw [e] at this; linarith
theorem root_form {a u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : ∀ t > 0, a ≤ (1 + t) * u + (1 + 1 / t) * v) : √a ≤ √u + √v := by
  have := le_of_all_t (a := a - u - v) hu hv fun t ht => by
    have e : (1 + 1 / t) * v = v + v / t := by field_simp
    have := h t ht; rw [e] at this; linarith
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [Real.sqrt_mul hu] at this
  nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
end Quantum.Reset
