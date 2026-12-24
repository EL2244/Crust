import Ml87.Pingo.Statement.Base.Coin
-- A copy of `Pingo.Coin.Statement.Coin`, cut to what is used here.
/-! # Pingo: the coin of an attempt -/
noncomputable section
namespace Pingo.Coin
open Common Finset Classical
open scoped ENNReal

/-- The mass of the digit `J` in units of `2⁻⁴⁷`: its own threshold, and what each cell with the alias `J` does not keep. -/
def Table.mass (t : Table) (J : Fin 16) : ℕ := t.th J + ∑ c with t.al c = J, (2 ^ 43 - t.th c)






/-- The geometric mass `(1 - ρ₀) ρ₀^e`, at every integer `e`. -/
def geometric (e : ℤ) : ℝ := (1 - rho) * rho ^ e

/-- The mass `x` lies within `1 ± ε` of `y`. -/
def Within (x : ℝ≥0∞) (y : ℝ) : Prop := ENNReal.ofReal ((1 - eps) * y) ≤ x ∧ x ≤ ENNReal.ofReal ((1 + eps) * y)

/-- Two tables, continued to all integers, lie within `1 ± ε` of the geometric masses. -/
def Near (t₀ t₁ : Table) : Prop := ∀ e : ℤ, Within (continued t₀ t₁ Set.univ e) (geometric e)

/-- **The rule of the first zero keeps with the chance of the threshold**, for `n` bits and each threshold below `2^n`. The
tables take `n = 43`. -/
def FirstZero : Prop := ∀ n th : ℕ, th < 2 ^ n → (unif (Fin n → Bool)).map (keeps th) true = th / 2 ^ n

/-- **The mass of a digit**, for each table with thresholds of 43 bits. -/
def DigitMass : Prop := ∀ t : Table, (∀ c, t.th c < 2 ^ 43) → ∀ J, (unif DigitBits).map t.digit J = t.mass J / 2 ^ 47

end Pingo.Coin
