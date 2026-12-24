import NistP.Formulas.Line
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! # Small facts that the generated proofs use -/
namespace NistP

variable {F : Type*} [Field F]

theorem pow23_ne (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0) (i j : ℕ) : (2 : F) ^ i * 3 ^ j ≠ 0 :=
  mul_ne_zero (pow_ne_zero i h₂) (pow_ne_zero j h₃)

theorem num_ne (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0) (i j : ℕ) {c : F} (h : c = 2 ^ i * 3 ^ j) :
    c ≠ 0 := h ▸ pow23_ne h₂ h₃ i j

theorem exists_inv {c : F} (h : c ≠ 0) : ∃ i, i * c = 1 := ⟨c⁻¹, inv_mul_cancel₀ h⟩

theorem exists_inv' {c : F} (h : c ≠ 0) : ∃ i, c * i = 1 := ⟨c⁻¹, mul_inv_cancel₀ h⟩

theorem inv_of_ne {i t : F} (h : i = t⁻¹) (ht : t ≠ 0) : i * t = 1 := h ▸ inv_mul_cancel₀ ht

theorem inv_of_eq {i t : F} (h : i = t⁻¹) (ht : t = 0) : i = 0 := by rw [h, ht, inv_zero]

end NistP
