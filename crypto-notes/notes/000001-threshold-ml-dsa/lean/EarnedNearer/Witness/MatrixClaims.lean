import EarnedNearer.Witness.Claims
/-! # A witness for the masked sum: good matrices at the shape of ML-DSA-87 -/
noncomputable section
namespace EarnedNearer.Witness
open Classical Common
open Smoothing (Rq nega)

/-- The places of a nonce: 7 polynomials in the first part and 8 in the second. -/
abbrev Places87 := (Fin 7 × Fin 256) ⊕ (Fin 8 × Fin 256)
/-- [A | I] on coefficients, for 8 by 7 polynomials modulo X^256 + 1 and q. -/
def barA (A : Fin 8 → Fin 7 → Rq) : Matrix (Fin 8 × Fin 256) Places87 Fq := Matrix.fromCols (fun p l => nega (A p.1 l.1) p.2 l.2) 1
/-- The matrix is good at each diagonal with widths from 23,000 on in the first part and from 4,200 on in the second. The rows with no check that
code/calc/variants/earned_nearer_more_present.py prints have such widths, at each set of refined places. -/
def GoodAtRows (A : Fin 8 → Fin 7 → Rq) : Prop :=
  ∀ V : Places87 → ℝ, (∀ p, 23000 ^ 2 ≤ V (.inl p)) → (∀ p, 4200 ^ 2 ≤ V (.inr p)) → Good choice (barA A) V
/-- All matrices but a share of 2^-300 are good at ζ₁ = 0.14 and ε₁ = 2^-1500, so some matrix is. -/
def Matrices : Prop :=
  mean (unif (Fin 8 → Fin 7 → Rq)) (fun A => ind ¬ GoodAtRows A) ≤ .ofReal (1 / 2 ^ 300) ∧ ∃ A, GoodAtRows A
end EarnedNearer.Witness
