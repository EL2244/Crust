import Mathlib
/-! # The challenge set B_τ, and evaluation at a root of X^256 + 1 -/

open Finset

namespace Common.Challenge

/-- The weight of a challenge in ML-DSA-65. -/
def τ : ℕ := 49

/-- Hamming weight: the number of nonzero coefficients. -/
def weight (c : Fin 256 → ℤ) : ℕ := #{k | c k ≠ 0}

/-- FIPS 204 section 7.3: B_w is the set of polynomials whose coefficients are -1, 0 or 1 and of which
exactly w are nonzero. -/
def ball (w : ℕ) : Finset (Fin 256 → ℤ) :=
  {c ∈ Fintype.piFinset fun _ => ({-1, 0, 1} : Finset ℤ) | weight c = w}

theorem mem_ball {w : ℕ} {c : Fin 256 → ℤ} :
    c ∈ ball w ↔ (∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1) ∧ weight c = w := by
  simp [ball, Fintype.mem_piFinset]

/-- c(ζ) = ∑ c_k ζ^k. -/
noncomputable def evalAt (c : Fin 256 → ℤ) (ζ : ℂ) : ℂ := ∑ k : Fin 256, (c k : ℂ) * ζ ^ (k : ℕ)

/-- |c(ζ)|², one eigenvalue of CᵀC. -/
noncomputable def spec (c : Fin 256 → ℤ) (ζ : ℂ) : ℝ := ‖evalAt c ζ‖ ^ 2

end Common.Challenge
