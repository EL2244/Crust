import NistP.Spec.Short
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Lines through two points

Chord and tangent in one statement. A slope `l` belongs to the line through `(x₁, y₁)` and
`(x₂, y₂)` (the tangent if they are equal) exactly if

* `y₂ - y₁ = l (x₂ - x₁)` and
* `l (y₁ + y₂) = x₁² + x₁ x₂ + x₂² + a`.

The second equation is the difference of the two curve equations divided by `x₂ - x₁`; for equal
points it is the tangent's equation. Both are polynomial, and such an `l` exists exactly if the sum
of the points is finite. The proofs of the formula catalogue rest on these lemmas.

The second equation is the unified slope of E. Brier and M. Joye, *Weierstraß elliptic curves and
side-channel attacks*, PKC 2002.
-/
namespace NistP

open WeierstrassCurve

variable {F : Type*} [Field F] {a b : F}

theorem short_nonsingular_iff (x y : F) :
    (short a b).Nonsingular x y ↔
      y ^ 2 = x ^ 3 + a * x + b ∧ (3 * x ^ 2 + a ≠ 0 ∨ 2 * y ≠ 0) := by
  rw [Affine.nonsingular_iff, short_equation_iff]
  refine and_congr Iff.rfl (or_congr (not_congr ?_) (not_congr ?_))
  · simp only [short]
    constructor <;> intro h <;> linear_combination -h
  · simp only [short]
    constructor <;> intro h <;> linear_combination h

/-- At a point with `2 y = 0` the tangent's numerator is not zero. -/
theorem IsAff.tangent_ne {P : Pt a b} {x y : F} (h : IsAff P x y) (hy : 2 * y = 0) :
    3 * x ^ 2 + a ≠ 0 := by
  obtain ⟨h, -⟩ := h
  rcases ((short_nonsingular_iff x y).1 h).2 with h | h
  · exact h
  · exact absurd hy h

/-- On a curve with non-zero discriminant every solution of the equation is a point. -/
theorem short_nonsingular_of_eqn (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (h2 : (2 : F) ≠ 0) {x y : F}
    (h : y ^ 2 = x ^ 3 + a * x + b) : (short a b).Nonsingular x y := by
  refine (short_nonsingular_iff x y).2 ⟨h, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨h1, h3⟩ := hc
  have hy : y = 0 := (mul_eq_zero.1 h3).resolve_left h2
  subst hy
  apply hd
  have ha : a = -3 * x ^ 2 := by linear_combination h1
  have hb : b = 2 * x ^ 3 := by rw [ha] at h; linear_combination -h
  rw [ha, hb]; ring

theorem IsAff.of_eqn (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (h2 : (2 : F) ≠ 0) {x y : F}
    (h : y ^ 2 = x ^ 3 + a * x + b) : ∃ P : Pt a b, IsAff P x y :=
  ⟨_, short_nonsingular_of_eqn hd h2 h, rfl⟩

variable [DecidableEq F]

/-- Equal points have equal coordinates. -/
theorem IsAff.same {P Q : Pt a b} {x₁ y₁ x₂ y₂ : F} (h₁ : IsAff P x₁ y₁) (h₂ : IsAff Q x₂ y₂)
    (h : P - Q = 0) : x₁ = x₂ ∧ y₁ = y₂ := by
  rw [sub_eq_zero] at h; subst h; exact h₁.unique h₂

theorem IsAff.congr {P Q : Pt a b} {x y : F} (h : IsAff P x y) (e : Q - P = 0) :
    IsAff Q x y := by
  rw [sub_eq_zero] at e; subst e; exact h

/-- Points with the same `x` are equal or opposite. -/
theorem IsAff.of_x_eq {P Q : Pt a b} {x₁ y₁ x₂ y₂ : F} (h₁ : IsAff P x₁ y₁) (h₂ : IsAff Q x₂ y₂)
    (h : x₁ = x₂) : P - Q = 0 ∨ P + Q = 0 := by
  rcases (h₁.x_eq_iff h₂).1 h with h | h
  · exact Or.inl (sub_eq_zero.2 h)
  · exact Or.inr (add_eq_zero_iff_eq_neg.2 h)

/-- Points that are neither equal nor opposite have different `x`. -/
theorem IsAff.x_sub_ne {P Q : Pt a b} {x₁ y₁ x₂ y₂ : F} (h₁ : IsAff P x₁ y₁) (h₂ : IsAff Q x₂ y₂)
    (hs : P - Q ≠ 0) (ha : P + Q ≠ 0) : x₁ - x₂ ≠ 0 := fun h =>
  (h₁.of_x_eq h₂ (sub_eq_zero.1 h)).elim hs ha

/-- Points with equal coordinates are equal. -/
theorem IsAff.sub_eq_zero_of_eq {P Q : Pt a b} {x₁ y₁ x₂ y₂ : F} (h₁ : IsAff P x₁ y₁)
    (h₂ : IsAff Q x₂ y₂) (hx : x₁ = x₂) (hy : y₁ = y₂) : P - Q = 0 := by
  subst hx hy; exact sub_eq_zero.2 (h₁.point_eq h₂)

theorem IsAff.two_mul_y_ne {P : Pt a b} {x y : F} (h : IsAff P x y) (hP : P + P ≠ 0) :
    2 * y ≠ 0 := fun hy => hP (h.add_self_eq_zero_iff.2 hy)

theorem IsAff.add_self_eq_zero {P : Pt a b} {x y : F} (h : IsAff P x y) (hy : y = 0) :
    P + P = 0 := h.add_self_eq_zero_iff.2 (by rw [hy, mul_zero])

/-- A point that is not of order two has `y ≠ 0`. -/
theorem IsAff.y_ne {P : Pt a b} {x y : F} (h : IsAff P x y) (hP : P + P ≠ 0) : y ≠ 0 :=
  fun hy => hP (h.add_self_eq_zero hy)

/-- A point of order two has `y = 0`. -/
theorem IsAff.y_eq_zero {P : Pt a b} {x y : F} (h : IsAff P x y) (h2 : (2 : F) ≠ 0)
    (hP : P + P = 0) : y = 0 :=
  (mul_eq_zero.1 (h.add_self_eq_zero_iff.1 hP)).resolve_left h2

/-- STATUS: if `l` satisfies the two polynomial equations of the line through two finite points
(chord or tangent), their sum is the finite point given by the usual formulas. -/
theorem IsAff.of_line {P Q : Pt a b} {x₁ y₁ x₂ y₂ l : F} (h₁ : IsAff P x₁ y₁) (h₂ : IsAff Q x₂ y₂)
    (r₁ : y₂ - y₁ = l * (x₂ - x₁)) (r₂ : l * (y₁ + y₂) = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + a) :
    IsAff (P + Q) (l ^ 2 - x₁ - x₂) (l * (x₁ - (l ^ 2 - x₁ - x₂)) - y₁) := by
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₂ = y₁ := by linear_combination r₁
    subst hy
    have hPQ : P = Q := h₁.point_eq h₂
    subst hPQ
    have hy : 2 * y₂ ≠ 0 := fun hy => h₁.tangent_ne hy (by linear_combination l * hy - r₂)
    have := h₁.double hy (l := l) (by linear_combination r₂)
    have e : l ^ 2 - x₁ - x₁ = l ^ 2 - 2 * x₁ := by ring
    rw [e]; exact this
  · exact h₁.add h₂ hx (by linear_combination r₁)

/-- STATUS: if the sum of two finite points is finite, there is a slope that satisfies the two
polynomial equations of the line through them, and the sum is given by the usual formulas. -/
theorem IsAff.exists_line {P Q : Pt a b} {x₁ y₁ x₂ y₂ : F} (h₁ : IsAff P x₁ y₁)
    (h₂ : IsAff Q x₂ y₂) (h : P + Q ≠ 0) :
    ∃ l x₃ y₃, y₂ - y₁ = l * (x₂ - x₁) ∧ l * (y₁ + y₂) = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + a ∧
      x₃ = l ^ 2 - x₁ - x₂ ∧ y₃ = l * (x₁ - x₃) - y₁ ∧ IsAff (P + Q) x₃ y₃ := by
  have key : ∃ l, y₂ - y₁ = l * (x₂ - x₁) ∧ l * (y₁ + y₂) = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + a := by
    by_cases hx : x₁ = x₂
    · have hPQ := (h₁.of_x_eq h₂ hx).resolve_right h
      obtain ⟨rfl, rfl⟩ := h₁.same h₂ hPQ
      have e : P = Q := sub_eq_zero.1 hPQ
      subst e
      have hy := h₁.two_mul_y_ne h
      refine ⟨(3 * x₁ ^ 2 + a) / (2 * y₁), by ring, ?_⟩
      have : (3 * x₁ ^ 2 + a) / (2 * y₁) * (2 * y₁) = 3 * x₁ ^ 2 + a := div_mul_cancel₀ _ hy
      linear_combination this
    · have hd : x₂ - x₁ ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
      have r₁ : y₂ - y₁ = (y₂ - y₁) / (x₂ - x₁) * (x₂ - x₁) := (div_mul_cancel₀ _ hd).symm
      refine ⟨(y₂ - y₁) / (x₂ - x₁), r₁, mul_right_cancel₀ hd ?_⟩
      linear_combination h₂.eqn - h₁.eqn - (y₁ + y₂) * r₁
  obtain ⟨l, r₁, r₂⟩ := key
  exact ⟨l, _, _, r₁, r₂, rfl, rfl, h₁.of_line h₂ r₁ r₂⟩

end NistP
