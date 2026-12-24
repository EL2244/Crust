import NistP.Formulas.Line

/-!
# Points on a line and on a parabola

The points in which a line or a parabola `y = α x² + β x + γ` meets the curve, counted with
multiplicity, sum to zero. Multiplicity is expressed by comparing coefficients:
`x³ + a x + b - (l x + c)² = ∏ (x - xᵢ)` and `(α x² + β x + γ)² - x³ - a x - b = α² ∏ (x - xᵢ)`.

The parabola through `P`, `P`, `Q` is that of K. Eisenträger, K. Lauter and P. L. Montgomery, *An efficient
procedure to double and add points on an elliptic curve*, ePrint 2002/112.
-/
namespace NistP

variable {F : Type*} [Field F] [DecidableEq F] {a b : F}

/-- STATUS: three points in which a line meets the curve (with multiplicity) sum to zero. -/
theorem IsAff.collinear {P Q R : Pt a b} {x₁ y₁ x₂ y₂ x₃ y₃ l c : F} (h₁ : IsAff P x₁ y₁)
    (h₂ : IsAff Q x₂ y₂) (h₃ : IsAff R x₃ y₃) (e₁ : y₁ = l * x₁ + c) (e₂ : y₂ = l * x₂ + c)
    (e₃ : y₃ = l * x₃ + c) (c₂ : x₁ + x₂ + x₃ = l ^ 2)
    (c₁ : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = a - 2 * l * c) : P + Q + R = 0 := by
  have h := h₁.of_line h₂ (l := l) (by linear_combination e₂ - e₁)
    (by linear_combination l * e₁ + l * e₂ - (x₁ + x₂) * c₂ + c₁)
  rw [add_eq_zero_iff_eq_neg]
  refine sub_eq_zero.1 (h.sub_eq_zero_of_eq h₃.neg ?_ ?_)
  · linear_combination -c₂
  · linear_combination e₃ - e₁ + l * c₂

/-- Three points with different `x` on a line sum to zero. -/
theorem IsAff.collinear_of_ne {P Q R : Pt a b} {x₁ y₁ x₂ y₂ x₃ y₃ l c : F} (h₁ : IsAff P x₁ y₁)
    (h₂ : IsAff Q x₂ y₂) (h₃ : IsAff R x₃ y₃) (e₁ : y₁ = l * x₁ + c) (e₂ : y₂ = l * x₂ + c)
    (e₃ : y₃ = l * x₃ + c) (n₁₂ : x₁ - x₂ ≠ 0) (n₁₃ : x₁ - x₃ ≠ 0) (n₂₃ : x₂ - x₃ ≠ 0) :
    P + Q + R = 0 := by
  have q₁ := h₁.eqn
  have q₂ := h₂.eqn
  have q₃ := h₃.eqn
  rw [e₁] at q₁; rw [e₂] at q₂; rw [e₃] at q₃
  have d₁₂ : l ^ 2 * (x₁ + x₂) + 2 * l * c = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + a :=
    mul_left_cancel₀ n₁₂ (by linear_combination q₁ - q₂)
  have d₁₃ : l ^ 2 * (x₁ + x₃) + 2 * l * c = x₁ ^ 2 + x₁ * x₃ + x₃ ^ 2 + a :=
    mul_left_cancel₀ n₁₃ (by linear_combination q₁ - q₃)
  have c₂ : x₁ + x₂ + x₃ = l ^ 2 := mul_left_cancel₀ n₂₃ (by linear_combination d₁₃ - d₁₂)
  exact h₁.collinear h₂ h₃ e₁ e₂ e₃ c₂ (by linear_combination d₁₂ + (x₁ + x₂) * c₂)

/-- STATUS: if three points lie on a parabola that meets the curve (with multiplicity) in them and
at the x-coordinate `x₄`, their sum is minus the parabola's point at `x₄`. -/
theorem IsAff.parabola {P Q R : Pt a b} {x₁ y₁ x₂ y₂ x₃ y₃ x₄ α β γ : F} (h₁ : IsAff P x₁ y₁)
    (h₂ : IsAff Q x₂ y₂) (h₃ : IsAff R x₃ y₃) (e₁ : y₁ = α * x₁ ^ 2 + β * x₁ + γ)
    (e₂ : y₂ = α * x₂ ^ 2 + β * x₂ + γ) (e₃ : y₃ = α * x₃ ^ 2 + β * x₃ + γ)
    (c₃ : α ^ 2 * (x₁ + x₂ + x₃ + x₄) = 1 - 2 * α * β)
    (c₂ : α ^ 2 * (x₁ * x₂ + x₃ * x₄ + (x₁ + x₂) * (x₃ + x₄)) = β ^ 2 + 2 * α * γ)
    (c₁ : α ^ 2 * (x₁ * x₂ * (x₃ + x₄) + x₃ * x₄ * (x₁ + x₂)) = a - 2 * β * γ) :
    IsAff (P + Q + R) x₄ (-(α * x₄ ^ 2 + β * x₄ + γ)) := by
  have hα : α ≠ 0 := by
    rintro rfl
    exact one_ne_zero (α := F) (by linear_combination -c₃)
  subst e₁ e₂ e₃
  have hS := h₁.of_line h₂ (l := α * (x₁ + x₂) + β) (by ring)
    (by linear_combination (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) * c₃ - (x₁ + x₂) * c₂ + c₁)
  generalize hX : (α * (x₁ + x₂) + β) ^ 2 - x₁ - x₂ = X at hS
  generalize hY : (α * (x₁ + x₂) + β) * (x₁ - X) - (α * x₁ ^ 2 + β * x₁ + γ) = Y at hS
  have eX : X = (α * (x₃ + x₄) + β) ^ 2 - x₃ - x₄ := by
    linear_combination -hX + (x₁ + x₂ - x₃ - x₄) * c₃
  have eY : Y = α * x₃ ^ 2 + β * x₃ + γ + (α * (x₃ + x₄) + β) * (X - x₃) :=
    mul_left_cancel₀ hα (by
      linear_combination -α * hY - (X + x₁ + x₂) * c₃ + c₂ + hX)
  have r₃₄ : (α * (x₃ + x₄) + β) * (α * x₃ ^ 2 + β * x₃ + γ + (α * x₄ ^ 2 + β * x₄ + γ))
      = x₃ ^ 2 + x₃ * x₄ + x₄ ^ 2 + a := by
    linear_combination (x₃ ^ 2 + x₃ * x₄ + x₄ ^ 2) * c₃ - (x₃ + x₄) * c₂ + c₁
  have h := hS.of_line h₃ (l := α * (x₃ + x₄) + β) (by linear_combination -eY)
    (by linear_combination r₃₄ + (α * (x₃ + x₄) + β) * eY - (X - x₄) * eX)
  convert h using 1
  · linear_combination eX
  · rw [show (α * (x₃ + x₄) + β) ^ 2 - X - x₃ = x₄ by linear_combination -eX]
    linear_combination eY

/-- STATUS: four points in which a parabola meets the curve (with multiplicity) sum to zero. -/
theorem IsAff.parabola_four {P Q R S : Pt a b} {x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ α β γ : F}
    (h₁ : IsAff P x₁ y₁) (h₂ : IsAff Q x₂ y₂) (h₃ : IsAff R x₃ y₃) (h₄ : IsAff S x₄ y₄)
    (e₁ : y₁ = α * x₁ ^ 2 + β * x₁ + γ) (e₂ : y₂ = α * x₂ ^ 2 + β * x₂ + γ)
    (e₃ : y₃ = α * x₃ ^ 2 + β * x₃ + γ) (e₄ : y₄ = α * x₄ ^ 2 + β * x₄ + γ)
    (c₃ : α ^ 2 * (x₁ + x₂ + x₃ + x₄) = 1 - 2 * α * β)
    (c₂ : α ^ 2 * (x₁ * x₂ + x₃ * x₄ + (x₁ + x₂) * (x₃ + x₄)) = β ^ 2 + 2 * α * γ)
    (c₁ : α ^ 2 * (x₁ * x₂ * (x₃ + x₄) + x₃ * x₄ * (x₁ + x₂)) = a - 2 * β * γ) :
    P + Q + R + S = 0 := by
  rw [add_eq_zero_iff_eq_neg]
  exact sub_eq_zero.1
    ((h₁.parabola h₂ h₃ e₁ e₂ e₃ c₃ c₂ c₁).sub_eq_zero_of_eq h₄.neg rfl (by rw [e₄]))

/-- Three points with different `x` on a parabola: the fourth x-coordinate is fixed by the sum of the
roots alone. -/
theorem IsAff.parabola_of_ne {P Q R : Pt a b} {x₁ y₁ x₂ y₂ x₃ y₃ x₄ α β γ : F}
    (h₁ : IsAff P x₁ y₁) (h₂ : IsAff Q x₂ y₂) (h₃ : IsAff R x₃ y₃)
    (e₁ : y₁ = α * x₁ ^ 2 + β * x₁ + γ) (e₂ : y₂ = α * x₂ ^ 2 + β * x₂ + γ)
    (e₃ : y₃ = α * x₃ ^ 2 + β * x₃ + γ)
    (n₁₂ : x₁ - x₂ ≠ 0) (n₁₃ : x₁ - x₃ ≠ 0) (n₂₃ : x₂ - x₃ ≠ 0)
    (c₃ : α ^ 2 * (x₁ + x₂ + x₃ + x₄) = 1 - 2 * α * β) :
    IsAff (P + Q + R) x₄ (-(α * x₄ ^ 2 + β * x₄ + γ)) := by
  have q₁ := h₁.eqn
  have q₂ := h₂.eqn
  have q₃ := h₃.eqn
  rw [e₁] at q₁; rw [e₂] at q₂; rw [e₃] at q₃
  obtain ⟨u, hu⟩ : ∃ u, u = β ^ 2 + 2 * α * γ
      - α ^ 2 * (x₁ * x₂ + x₃ * x₄ + (x₁ + x₂) * (x₃ + x₄)) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = α ^ 2 * (x₁ * x₂ * (x₃ + x₄) + x₃ * x₄ * (x₁ + x₂))
      - (a - 2 * β * γ) := ⟨_, rfl⟩
  have d₁₂ : u * (x₁ + x₂) + v = 0 := mul_left_cancel₀ n₁₂ (by
    rw [hu, hv]; linear_combination q₁ - q₂ - (x₁ ^ 3 - x₂ ^ 3) * c₃)
  have d₁₃ : u * (x₁ + x₃) + v = 0 := mul_left_cancel₀ n₁₃ (by
    rw [hu, hv]; linear_combination q₁ - q₃ - (x₁ ^ 3 - x₃ ^ 3) * c₃)
  have u0 : u = 0 := mul_left_cancel₀ n₂₃ (by linear_combination d₁₂ - d₁₃)
  have v0 : v = 0 := by rw [u0] at d₁₂; linear_combination d₁₂
  exact h₁.parabola h₂ h₃ e₁ e₂ e₃ c₃ (by linear_combination hu - u0) (by linear_combination v0 - hv)

end NistP
