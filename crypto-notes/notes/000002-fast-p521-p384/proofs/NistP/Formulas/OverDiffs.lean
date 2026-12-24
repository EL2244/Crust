import NistP.Formulas.OverThree

/-!
# The sum of three points by one parabola, from differences of the ordinates

The rule of `OverThree.lean` in the form of `three-points-10m2s`, which reads the y-coordinates by their differences only.
The y-coordinate agrees with the other form on the curve only.
-/
namespace NistP.Over

variable {F : Type*} [Field F] [DecidableEq F] {a b : F} {A B C : Pt a b}
  {f X₁ N₁ X₂ N₂ X₃ N₃ : F}

/-- `A + B + C` in one step, from differences of the y-coordinates; the denominator grows by `t = n g`. -/
theorem three_diffs (h2 : (2 : F) ≠ 0) {f' X N : F} (h₁ : Over A f X₁ N₁) (h₂ : Over B f X₂ N₂)
    (h₃ : Over C f X₃ N₃) (n g t c v q : F) (hf' : f' ≠ 0) (hf : f' = f * (n * g))
    (hn : n = (N₁ - N₂) * (X₁ - X₃) - (N₁ - N₃) * (X₁ - X₂)) (ht : t = n * g)
    (hc : c = (X₃ - X₂) * (X₃ - X₁) * g) (hv : v = 2 * (X₂ - X₁) * c)
    (hq : q = (N₃ - N₁) * (2 * (N₂ - N₁) * (X₃ - X₂) + (N₃ - N₂) * (X₂ - X₁)) * g)
    (hX : X = v ^ 2 + 2 * c * (N₂ - N₁) * t + (X₁ + X₂ - X₃) * t ^ 2)
    (hN : 2 * N = t ^ 2 * (q - (N₂ - N₁) * t) + 2 * v * (3 * X - v ^ 2)) :
    Over (A + B + C) f' X N := by
  refine three h2 h₁ h₂ h₃ n g _ hf' hf hn rfl ?_ ?_
  · rw [hX, hv, hc, ht, hn]; ring
  · obtain ⟨x₁, y₁, p₁, rfl, rfl⟩ := h₁
    obtain ⟨x₂, y₂, p₂, rfl, rfl⟩ := h₂
    obtain ⟨x₃, y₃, p₃, rfl, rfl⟩ := h₃
    apply mul_left_cancel₀ h2
    rw [hN, hX, hq, hv, hc, ht, hn]
    linear_combination 16 * f ^ 18 * g ^ 3 * ((y₁ - y₂) * (x₁ - x₃) - (y₁ - y₃) * (x₁ - x₂)) ^ 2 *
      ((x₂ - x₃) * p₁.eqn - (x₁ - x₃) * p₂.eqn + (x₁ - x₂) * p₃.eqn)

end NistP.Over
