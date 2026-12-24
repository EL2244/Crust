import LowerBounds.Squares.Statement.Count

/-!
# Higher powers and towers of roots

An engine may open a cube, or square a value that is itself a square. Each root then solves an equation of some degree
over the roots before it, and the degrees multiply. So in a tower an opened value of degree two hides at most one bit.
-/

noncomputable section

namespace LowerBounds.Squares

open MvPolynomial

variable {F Cell : Type*} [Field F]

/-- A list of roots with degrees, newest first. Root `a` of degree `d` has a shown value `a ^ d + ∑ k < d, coef k * a ^ k`,
whose coefficients are polynomials in the earlier roots. -/
inductive Tower (L : List (Shown F Cell)) : List (Cell × ℕ) → Prop
  | nil : Tower L []
  | cons {rs : List (Cell × ℕ)} (a : Cell) (d : ℕ) (coef : Fin d → MvPolynomial Cell F) (v : F) :
      Tower L rs → 0 < d → (∀ k, ∀ c ∈ (coef k).vars, c ∈ rs.map Prod.fst) →
      (⟨X a ^ d + ∑ k, coef k * X a ^ (k : ℕ), v⟩ : Shown F Cell) ∈ L → Tower L ((a, d) :: rs)

/-- **The count for towers.** At most the product of the degrees many nonces fit the shown values. -/
def TowerClaim : Prop :=
  ∀ (F K Cell : Type) [Field F] [Field K] [Algebra F K] [Infinite K] (rs : List (Cell × ℕ))
    (L : List (Shown F Cell)) (n : ℕ) (y : Fin n → MvPolynomial Cell F),
    Triangular K {c | c ∈ rs.map Prod.fst} L → Tower L rs → (nonces K L y).Finite →
    (nonces K L y).ncard ≤ (rs.map Prod.snd).prod ∧ (nonces F L y).Finite ∧
      (nonces F L y).ncard ≤ (rs.map Prod.snd).prod

end LowerBounds.Squares

end
