import NistP.Formulas.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum

/-! # Points with given coordinates, for the witnesses in `Formulas/Exact` -/
namespace NistP.Witness

variable {F : Type*} [Field F] [DecidableEq F] {a b : F} {P Q R : Pt a b} {x y x₁ y₁ x₂ y₂ : F}

theorem move (h : IsAff P x y₁) (e : Q - P = 0) (hy : y = y₁) : IsAff Q x y := hy ▸ h.congr e

theorem equal (h₁ : IsAff P x₁ y₁) (h₂ : IsAff Q x₂ y₂) (hx : x₁ = x₂) (hy : y₁ = y₂)
    (e : R = P - Q) : R = 0 := e ▸ h₁.sub_eq_zero_of_eq h₂ hx hy

theorem opposite (h₁ : IsAff P x₁ y₁) (h₂ : IsAff Q x₂ y₂) (hx : x₁ = x₂) (hy : y₁ = -y₂)
    (e : R = P + Q) : R = 0 := by
  rw [e, ← sub_neg_eq_add]; exact h₁.sub_eq_zero_of_eq h₂.neg hx hy

theorem sum (h₁ : IsAff P x₁ y₁) (h₂ : IsAff Q x₂ y₂) (l : F) (e : R = P + Q)
    (r₁ : y₂ - y₁ = l * (x₂ - x₁)) (r₂ : l * (y₁ + y₂) = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + a)
    (hx : x = l ^ 2 - x₁ - x₂) (hy : y = l * (x₁ - x) - y₁) : IsAff R x y := by
  subst e hx hy; exact h₁.of_line h₂ r₁ r₂

end NistP.Witness
