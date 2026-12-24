import Ml87.Pingo.Statement.Lift
/-! # What the lift loses

The lift (`Lifts`) turns an advantage `x` into `K_α^(1/α) x^(1 - 1/α)`. At `x = 2^(-λ)` this is `2^(b - λ)` for a loss of `b` bits. Here `x` stands for the
whole sum under the power, the factor
`e^Λ_L` is left aside, and the largest moment is over all real centres.

**Limits.** `Shape` is for the lift alone. `Best` shows for the 61-bit key alone that the listed order is within 0.2 bit of the best. The figures at `2⁻²⁴⁹`
are for one call of the hash, with no work of the reduction, and at `2⁻¹⁶¹` the three keys lose 48.6, 8.0 and 0.7 bits at the best orders (computed). No claim
prices MLWE, so none gives a level of security. -/
noncomputable section
namespace Ml87.Pingo.Lift
open Real

/-- The term of the lift at the advantage `2^(-λ)`. -/
def term (a : ℝ × ℝ) (α lam : ℝ) : ℝ := (K a α).toReal ^ (1 / α) * (2 ^ (-lam)) ^ (1 - 1 / α)
/-- At the order `α` the lift loses `lo` to `hi` bits. -/
def Loses (a : ℝ × ℝ) (α lam lo hi : ℝ) : Prop := 2 ^ (lo - lam) ≤ term a α lam ∧ term a α lam ≤ 2 ^ (hi - lam)

/-- Twelve columns: the second width, an order, and an interval for the bits. -/
def columns : List (ℚ × ℚ × ℚ × ℚ) := [(1.8, 3.9, 114.5, 114.6), (1.9, 5.3, 88.7, 88.8), (2.0, 7.1, 67.0, 67.1), (2.03, 7.7, 61.35, 61.4),
  (2.1, 9.7, 49.5, 49.6), (2.2, 14, 35.8, 35.9), (2.4, 28, 17.65, 17.7), (2.55, 51, 9.9, 9.95), (2.7, 95, 5.3, 5.35), (2.9, 229, 2.2, 2.25),
  (3.1, 596, 0.855, 0.86), (3.3, 1629, 0.31, 0.315)]
/-- **The loss on each column**, at an advantage of `2⁻²⁴⁹`, with the first width 0.6 above the second. -/
def Table : Prop := ∀ x ∈ columns, Loses (x.1 + 0.6, x.1) x.2.1 249 x.2.2.1 x.2.2.2
/-- **The three lifted keys**, at their own widths: 61, 10 and 1 bit. -/
def Keys : Prop := Loses (2.7, 2.03) 7.7 249 61.2 61.3 ∧ Loses (3.0, 2.55) 51 249 9.9 10 ∧ Loses (3.6, 3.1) 596 249 0.86 0.87
/-- **The loss of the 61-bit key falls as the advantage grows.** -/
def Shape : Prop := Loses (2.7, 2.03) 5.8 143 45.5 45.6 ∧ Loses (2.7, 2.03) 2.2 20 14.4 14.5
/-- **No order brings the loss of the 61-bit key under 61.1 bits** at `2⁻²⁴⁹`. -/
def Best : Prop := ∀ α : ℝ, 1 < α → 2 ^ (61.1 - 249 : ℝ) ≤ term (2.7, 2.03) α 249
end Ml87.Pingo.Lift
