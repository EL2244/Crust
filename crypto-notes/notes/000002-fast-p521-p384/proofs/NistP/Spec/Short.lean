import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Short Weierstrass curves

`short a b` is `y^2 = x^3 + a x + b`. Its points and their group law are Mathlib's.
-/
namespace NistP

open WeierstrassCurve

/-- The curve `y^2 = x^3 + a x + b`. -/
def short {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve.Affine R := ⟨0, 0, 0, a, b⟩

/-- The points of `y^2 = x^3 + a x + b`, with the point at infinity as `0`. -/
abbrev Pt {R : Type*} [CommRing R] (a b : R) := (short a b).Point

/-- `P` is the finite point with affine coordinates `(x, y)`. -/
def IsAff {R : Type*} [CommRing R] {a b : R} (P : Pt a b) (x y : R) : Prop :=
  ∃ h : (short a b).Nonsingular x y, P = .some x y h

variable {F : Type*} [Field F] {a b : F}

theorem short_equation_iff (x y : F) :
    (short a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [Affine.equation_iff]; simp [short]

theorem IsAff.eqn {P : Pt a b} {x y : F} (h : IsAff P x y) : y ^ 2 = x ^ 3 + a * x + b := by
  obtain ⟨h, -⟩ := h
  exact (short_equation_iff x y).1 h.1

theorem IsAff.ne_zero {P : Pt a b} {x y : F} (h : IsAff P x y) : P ≠ 0 := by
  obtain ⟨h, rfl⟩ := h
  exact Affine.Point.some_ne_zero h

theorem exists_isAff {P : Pt a b} (h : P ≠ 0) : ∃ x y, IsAff P x y := by
  cases P with
  | zero => exact absurd rfl h
  | some x y hn => exact ⟨x, y, hn, rfl⟩

theorem IsAff.unique {P : Pt a b} {x y x' y' : F} (h : IsAff P x y) (h' : IsAff P x' y') :
    x = x' ∧ y = y' := by
  obtain ⟨h, rfl⟩ := h
  obtain ⟨h', e⟩ := h'
  cases e; exact ⟨rfl, rfl⟩

theorem IsAff.point_eq {P Q : Pt a b} {x y : F} (h : IsAff P x y) (h' : IsAff Q x y) : P = Q := by
  obtain ⟨h, rfl⟩ := h
  obtain ⟨h', rfl⟩ := h'
  rfl

theorem IsAff.neg {P : Pt a b} {x y : F} (h : IsAff P x y) : IsAff (-P) x (-y) := by
  obtain ⟨h, rfl⟩ := h
  have e : (short a b).negY x y = -y := by simp [short, Affine.negY]
  refine ⟨e ▸ (Affine.nonsingular_neg x y).mpr h, ?_⟩
  rw [Affine.Point.neg_some]; congr 1

/-- Two finite points have the same `x` exactly if they are equal or opposite. -/
theorem IsAff.x_eq_iff {P Q : Pt a b} {x₁ y₁ x₂ y₂ : F} (h₁ : IsAff P x₁ y₁)
    (h₂ : IsAff Q x₂ y₂) : x₁ = x₂ ↔ P = Q ∨ P = -Q := by
  obtain ⟨h₁, rfl⟩ := h₁
  obtain ⟨h₂, rfl⟩ := h₂
  exact Affine.Point.X_eq_iff

variable [DecidableEq F]

/-- The chord rule: `l` is any slope with `l (x₁ - x₂) = y₁ - y₂`. -/
theorem IsAff.add {P Q : Pt a b} {x₁ y₁ x₂ y₂ l : F} (h₁ : IsAff P x₁ y₁) (h₂ : IsAff Q x₂ y₂)
    (hx : x₁ ≠ x₂) (hl : l * (x₁ - x₂) = y₁ - y₂) :
    IsAff (P + Q) (l ^ 2 - x₁ - x₂) (l * (x₁ - (l ^ 2 - x₁ - x₂)) - y₁) := by
  obtain ⟨h₁, rfl⟩ := h₁
  obtain ⟨h₂, rfl⟩ := h₂
  have hs : (short a b).slope x₁ x₂ y₁ y₂ = l := by
    rw [Affine.slope_of_X_ne hx, div_eq_iff (sub_ne_zero.2 hx), hl]
  have hX : (short a b).addX x₁ x₂ ((short a b).slope x₁ x₂ y₁ y₂) = l ^ 2 - x₁ - x₂ := by
    rw [hs]; simp [short, Affine.addX]
  have hY : (short a b).addY x₁ x₂ y₁ ((short a b).slope x₁ x₂ y₁ y₂)
      = l * (x₁ - (l ^ 2 - x₁ - x₂)) - y₁ := by
    rw [hs]; simp [short, Affine.addY, Affine.negAddY, Affine.negY, Affine.addX]; ring
  rw [Affine.Point.add_of_X_ne hx]
  rw [← hY, ← hX]
  exact ⟨_, rfl⟩

/-- The tangent rule: `l` is any slope with `2 y l = 3 x^2 + a`, and `2 y ≠ 0`. -/
theorem IsAff.double {P : Pt a b} {x y l : F} (h : IsAff P x y) (hy : 2 * y ≠ 0)
    (hl : l * (2 * y) = 3 * x ^ 2 + a) :
    IsAff (P + P) (l ^ 2 - 2 * x) (l * (x - (l ^ 2 - 2 * x)) - y) := by
  obtain ⟨h, rfl⟩ := h
  have e : (short a b).negY x y = -y := by simp [short, Affine.negY]
  have hy' : y ≠ (short a b).negY x y := by
    rw [e]; intro h; apply hy; linear_combination h
  have hs : (short a b).slope x x y y = l := by
    rw [Affine.slope_of_Y_ne rfl hy', e, div_eq_iff (by simpa [two_mul] using hy)]
    simp [short]; linear_combination -hl
  have hX : (short a b).addX x x ((short a b).slope x x y y) = l ^ 2 - 2 * x := by
    rw [hs]; simp [short, Affine.addX]; ring
  have hY : (short a b).addY x x y ((short a b).slope x x y y)
      = l * (x - (l ^ 2 - 2 * x)) - y := by
    rw [hs]; simp [short, Affine.addY, Affine.negAddY, Affine.negY, Affine.addX]; ring
  rw [Affine.Point.add_self_of_Y_ne hy']
  rw [← hY, ← hX]
  exact ⟨_, rfl⟩

/-- A finite point has order two exactly if `2 y = 0`. -/
theorem IsAff.add_self_eq_zero_iff {P : Pt a b} {x y : F} (h : IsAff P x y) :
    P + P = 0 ↔ 2 * y = 0 := by
  constructor
  · intro h0
    have : P = -P := eq_neg_of_add_eq_zero_left h0
    have h' : IsAff P x (-y) := by rw [this]; exact h.neg
    have := (h.unique h').2
    linear_combination this
  · intro hy
    have : -y = y := by linear_combination -hy
    have h' := h.neg
    rw [this] at h'
    exact add_eq_zero_iff_eq_neg.2 (h.point_eq h')

end NistP
