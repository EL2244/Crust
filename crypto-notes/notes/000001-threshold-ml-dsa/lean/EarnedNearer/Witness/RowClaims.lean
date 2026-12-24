import EarnedNearer.Witness.MatrixClaims
/-! # The masked sum in numbers, at the shape of ML-DSA-87 -/
noncomputable section
namespace EarnedNearer.Witness
open Classical Real Common
open Smoothing (Rq)

/-- For a matrix that is good at the rows, the widths of a row, M = 1.1757, three shifts of length at most 0.03 at any angles and tests in
the band at d₀ = 2^-57, the moment of order 384 of the real sum against the ideal one is at most exp (3 · 2^-30). This M is that of a row for 19 signers, and
the claim does not reach the levels of this row that lie above 0.03. -/
def AtRow : Prop := ∀ A, GoodAtRows A → ∀ V : Places87 → ℝ, (∀ p, 23000 ^ 2 ≤ V (.inl p)) → (∀ p, 4200 ^ 2 ≤ V (.inr p)) →
  ∀ (w : Fin 3 → Fin 8 × Fin 256 → Fq) (v : Fin 3 → Places87 → ℝ) (p : Fin 3 → (Places87 → ℤ) → ℝ),
    (∀ i, len V (v i) ≤ 0.03) → (∀ i y, InBand (1 / 2 ^ 57) (theta V 1.1757 (v i) y) (p i y)) →
    renyi 384 (sumOf (barA A) w fun i y => phi V (fun j => y j) * p i y) (sumOf (barA A) w fun i y => phi V fun j => y j + v i j) ≤
      .ofReal (exp (3 / 2 ^ 30))
end EarnedNearer.Witness
