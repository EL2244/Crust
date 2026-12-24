import NistP.Formulas.Over
import NistP.Formulas.MultiAdd

/-!
# The sum of three points by one parabola, as a rule over common denominators

The affine form is in `MultiAdd.lean`. For adding several points by one function see C. Costello and K. Lauter,
ePrint 2011/306.
-/
namespace NistP.Over

variable {F : Type*} [Field F] [DecidableEq F] {a b : F} {A B C : Pt a b}
  {f X₁ N₁ X₂ N₂ X₃ N₃ : F}

/-- The denominator of `A + B + C` in one step vanishes exactly if two of the points are equal or
the sum is the point at infinity. -/
theorem three_ne_zero_iff (h2 : (2 : F) ≠ 0) (hf : f ≠ 0) (h₁ : Over A f X₁ N₁) (h₂ : Over B f X₂ N₂)
    (h₃ : Over C f X₃ N₃) : (N₁ - N₂) * (X₁ - X₃) - (N₁ - N₃) * (X₁ - X₂) ≠ 0 ↔
      A - B ≠ 0 ∧ A - C ≠ 0 ∧ B - C ≠ 0 ∧ A + B + C ≠ 0 := by
  obtain ⟨x₁, y₁, h₁, rfl, rfl⟩ := h₁
  obtain ⟨x₂, y₂, h₂, rfl, rfl⟩ := h₂
  obtain ⟨x₃, y₃, h₃, rfl, rfl⟩ := h₃
  rw [show (2 * y₁ * f ^ 3 - 2 * y₂ * f ^ 3) * (x₁ * f ^ 2 - x₃ * f ^ 2)
      - (2 * y₁ * f ^ 3 - 2 * y₃ * f ^ 3) * (x₁ * f ^ 2 - x₂ * f ^ 2)
      = 2 * f ^ 5 * add3N x₁ y₁ x₂ y₂ x₃ y₃ by simp only [add3N]; ring,
    mul_ne_zero_iff, sub_ne_zero, sub_ne_zero, sub_ne_zero]
  constructor
  · rintro ⟨-, hn⟩
    have hAB : A ≠ B := by
      rintro rfl; obtain ⟨rfl, rfl⟩ := h₁.unique h₂; exact hn (by simp only [add3N]; ring)
    have hAC : A ≠ C := by
      rintro rfl; obtain ⟨rfl, rfl⟩ := h₁.unique h₃; exact hn (by simp only [add3N]; ring)
    have hBC : B ≠ C := by
      rintro rfl; obtain ⟨rfl, rfl⟩ := h₂.unique h₃; exact hn (by simp only [add3N]; ring)
    exact ⟨hAB, hAC, hBC, fun h0 => hn (h₁.add_three_zero h₂ h₃ hAB hAC hBC h0).1⟩
  · rintro ⟨hAB, hAC, hBC, h0⟩
    exact ⟨mul_ne_zero h2 (pow_ne_zero _ hf),
      fun h => h0 (h₁.add_three_of_add3N h₂ h₃ hAB hAC hBC h)⟩

/-- `A + B + C` in one step; the denominator grows by `n g`. -/
theorem three (h2 : (2 : F) ≠ 0) {f' X N : F} (h₁ : Over A f X₁ N₁) (h₂ : Over B f X₂ N₂)
    (h₃ : Over C f X₃ N₃) (n g u : F) (hf' : f' ≠ 0) (hf : f' = f * (n * g))
    (hn : n = (N₁ - N₂) * (X₁ - X₃) - (N₁ - N₃) * (X₁ - X₂))
    (hu : u = 4 * ((X₁ - X₂) * (X₁ - X₃)) ^ 2 * (X₂ - X₃)
      - n * ((N₁ - N₂) * (X₁ - X₃) + (N₁ - N₃) * (X₁ - X₂)))
    (hX : X = ((X₂ - X₃) * u + X₁ * n ^ 2) * g ^ 2)
    (hN : N = -(N₁ * n ^ 3 + u * (4 * ((X₁ - X₂) * (X₁ - X₃) * (X₂ - X₃) ^ 2) + n * (N₃ - N₂))) * g ^ 3) :
    Over (A + B + C) f' X N := by
  have hf0 : f ≠ 0 := fun h => hf' (by rw [hf, h, zero_mul])
  have hn0 : n ≠ 0 := fun h => hf' (by rw [hf, h, zero_mul, mul_zero])
  obtain ⟨hAB, hAC, hBC, h0⟩ := (three_ne_zero_iff h2 hf0 h₁ h₂ h₃).1 (hn ▸ hn0)
  obtain ⟨x₁, y₁, h₁, rfl, rfl⟩ := h₁
  obtain ⟨x₂, y₂, h₂, rfl, rfl⟩ := h₂
  obtain ⟨x₃, y₃, h₃, rfl, rfl⟩ := h₃
  obtain ⟨x, y, hS, hx, hy, -⟩ :=
    h₁.add_three h₂ h₃ (sub_ne_zero.1 hAB) (sub_ne_zero.1 hAC) (sub_ne_zero.1 hBC) h0
  have e1 : n = 2 * f ^ 5 * add3N x₁ y₁ x₂ y₂ x₃ y₃ := by rw [hn]; simp only [add3N]; ring
  have e2 : u = 4 * f ^ 10 * add3U x₁ y₁ x₂ y₂ x₃ y₃ := by
    rw [hu, e1]; simp only [add3U]; ring
  have e3 : X = 4 * f ^ 12 * add3X x₁ y₁ x₂ y₂ x₃ y₃ * g ^ 2 := by
    rw [hX, e1, e2]; simp only [add3X]; ring
  have e4 : N = 16 * f ^ 18 * add3Y x₁ y₁ x₂ y₂ x₃ y₃ * g ^ 3 := by
    rw [hN, e1, e2]; simp only [add3Y]; ring
  exact ⟨x, y, hS, by rw [e3, hf, e1, ← hx]; ring, by rw [e4, hf, e1, ← hy]; ring⟩

end NistP.Over
