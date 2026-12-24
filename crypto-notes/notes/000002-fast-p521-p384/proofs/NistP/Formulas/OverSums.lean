import NistP.Formulas.OverThree

/-!
# The sum of three points by one parabola, from the sums of the coordinates

The four points of the curve on the parabola `x^2 + k x + j = r y` have x-coordinates that add up to `r^2 - 2 k` and
ordinates that add up to `r^3 - 3 k r`. This gives the rule of `OverThree.lean` in a form that reads only the sums of
the three given x-coordinates and y-coordinates. The y-coordinate agrees with the other form on the curve only.
-/
namespace NistP.Over

variable {F : Type*} [Field F] [DecidableEq F] {a b : F} {A B C : Pt a b}
  {f X₁ N₁ X₂ N₂ X₃ N₃ : F}

/-- `A + B + C` in one step, from the sums of the coordinates; the denominator grows by `t = n g`. -/
theorem three_sums (h2 : (2 : F) ≠ 0) {f' X N : F} (h₁ : Over A f X₁ N₁) (h₂ : Over B f X₂ N₂)
    (h₃ : Over C f X₃ N₃) (n g t d k : F) (hf' : f' ≠ 0) (hf : f' = f * (n * g))
    (hn : n = (N₁ - N₂) * (X₁ - X₃) - (N₁ - N₃) * (X₁ - X₂)) (ht : t = n * g)
    (hd : d = 2 * ((X₁ - X₂) * (X₁ - X₃) * (X₂ - X₃)) * g)
    (hk : k = ((N₁ - N₃) * (X₁ - X₂) * (X₁ + X₂) - (N₁ - N₂) * (X₁ - X₃) * (X₁ + X₃)) * g)
    (hX : X = d ^ 2 - 2 * (t * k) - (X₁ + X₂ + X₃) * t ^ 2)
    (hN : N = (N₁ + N₂ + N₃) * t ^ 3 - 2 * (d * (d ^ 2 - 3 * (t * k)))) :
    Over (A + B + C) f' X N := by
  refine three h2 h₁ h₂ h₃ n g _ hf' hf hn rfl ?_ ?_
  · rw [hX, hd, hk, ht, hn]; ring
  · obtain ⟨x₁, y₁, p₁, rfl, rfl⟩ := h₁
    obtain ⟨x₂, y₂, p₂, rfl, rfl⟩ := h₂
    obtain ⟨x₃, y₃, p₃, rfl, rfl⟩ := h₃
    rw [hN, hd, hk, ht, hn]
    linear_combination 32 * f ^ 18 * g ^ 3 * ((y₁ - y₂) * (x₁ - x₃) - (y₁ - y₃) * (x₁ - x₂)) ^ 2 *
      ((x₂ - x₃) * p₁.eqn - (x₁ - x₃) * p₂.eqn + (x₁ - x₂) * p₃.eqn)

end NistP.Over
