import NistP.Formulas.Shipped.SumFromSlope1m1s
/-! # Additions that are decided by a difference of x-coordinates -/
namespace NistP.Models.Apart

variable {F : Type*} [Field F] [DecidableEq F]

theorem jac_apart {a b X₁ Y₁ Z X₂ Y₂ : F} {P Q : Pt a b} (π₁ : Rep.jac P X₁ Y₁ Z) (π₂ : Rep.jac Q X₂ Y₂ Z)
    (ν : X₁ - X₂ ≠ 0) : P ≠ Q ∧ P ≠ -Q := by
  obtain ⟨_, _, p, -, rfl, -⟩ := π₁
  obtain ⟨_, _, q, -, rfl, -⟩ := π₂
  exact ⟨fun e => ν (by rw [(p.unique (e ▸ q)).1, sub_self]), fun e => ν (by rw [(p.unique (e ▸ q.neg)).1, sub_self])⟩

/-- The sum from `m` times the slope and the sums of the coordinates. -/
theorem jac_chord_sym (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0) {a b x₁ y₁ f x₂ y₂ m u X Y : F} {P Q : Pt a b}
    (π₁ : Rep.jac P x₁ y₁ f) (π₂ : Rep.jac Q x₂ y₂ f) (ν₀ : m ≠ 0) (ν₁ : x₁ - x₂ ≠ 0)
    (ω₀ : u * (x₂ - x₁) = m * (y₂ - y₁)) (ω₁ : X = u ^ 2 - m ^ 2 * (x₁ + x₂))
    (ω₂ : 2 * Y = u * (m ^ 2 * (x₁ + x₂) - 2 * X) - m ^ 3 * (y₁ + y₂)) : Rep.jac (P + Q : Pt a b) X Y (f * m) := by
  obtain ⟨X', Y', e⟩ := Formulas.sum_from_slope_1m1s.shape u (m ^ 2 * x₁) (m ^ 2 * x₂) (m ^ 3 * y₁)
  have := Formulas.sum_from_slope_1m1s.correct h₂ h₃ π₁ π₂ ν₀ ω₀ rfl rfl rfl e (jac_apart π₁ π₂ ν₁).1 (jac_apart π₁ π₂ ν₁).2
  obtain ⟨e₁, e₂⟩ : X' = u ^ 2 - m ^ 2 * x₁ - m ^ 2 * x₂ ∧ Y' = u * (m ^ 2 * x₁ - X') - m ^ 3 * y₁ :=
    Formulas.sum_from_slope_1m1s.lines e fun h h' => ⟨h, h'⟩
  obtain rfl : X' = X := by rw [e₁, ω₁]; ring
  obtain rfl : Y' = Y := mul_left_cancel₀ h₂ (by rw [ω₂, e₂]; linear_combination (-m ^ 2) * ω₀)
  exact this

end NistP.Models.Apart
