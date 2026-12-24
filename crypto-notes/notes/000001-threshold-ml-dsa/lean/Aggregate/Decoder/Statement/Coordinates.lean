import Aggregate.Outer.Statement.Basis
import Aggregate.Outer.Statement.RootSearch

/-!
# From coefficients to the coordinates of a table, by sums alone

A table lists a polynomial in the basis whose element `j` is the product of `s_b` over the set bits `b` of `j`, where
`s_0 = X` and `s_(b+1) = s_b^2 + s_b`. Write `p = p₀(X^2 + X) + X p₁(X^2 + X)`. Then the even coordinates of `p` are those
of `p₀`, and the odd ones are those of `p₁`. In characteristic 2 this takes sums and no product, and the definitions below
have no product in scope. A list of length `n` takes fewer than `n^2` sums.
-/

namespace Aggregate.Decode

section Routine
variable {K : Type} [Zero K] [Add K]
/-- The sums of all tails. The first is the value at 1, and the others list the quotient by `X + 1`. -/
def sums : List K → List K
  | [] => []
  | a :: p => let s := sums p; (a + s.headD 0) :: s
/-- The lists of `p₀` and `p₁`, by at most the given number of divisions by `X^2 + X`. -/
def halves : ℕ → List K → List K × List K
  | n + 1, a :: p => let s := sums p; let h := halves n s.tail; (a :: h.1, s.headD 0 :: h.2)
  | _, _ => ([], [])
/-- The first `2^n` coordinates of a polynomial with at most `2^n` coefficients. -/
def coords : ℕ → List K → List K
  | 0, p => [p.headD 0]
  | n + 1, p => let h := halves p.length p
    ((coords n h.1).zip (coords n h.2)).flatMap fun c => [c.1, c.2]
end Routine

/-- **The list holds the coordinates.** -/
def CoordsStmt : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] (n : ℕ) (p : List K), p.length ≤ 2 ^ n →
    ∀ j, (coords n p).getD j 0 = Iop.coord j (Iop.RootSearch.ofPath p)

end Aggregate.Decode
