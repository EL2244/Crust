import MoulinTables.Statement.Test
import MoulinTables.Proof.Moment.Lists

/-! # The moment of the tilted tables: one place -/
noncomputable section
namespace MoulinTables.Moment
open Common Finset Real
open MoulinCores (bits)
open scoped ENNReal

/-- The mass of a value, from the masses of the magnitudes in the unit `2^-b`. -/
def massOf (ms : List ℕ) (b : ℕ) (x : ℤ) : ℝ := ms.getD x.natAbs 0 / 2 ^ (if x = 0 then b else b + 1)
def wideList : Row → List ℕ | .twoSmall => wideB | _ => wideA
def narrowList : Row → List ℕ | .twoSmall => narrowB | _ => narrowA
/-- The tables have these masses. -/
def Masses : Prop := ∀ (r : Row) (x : ℤ), Row.signed r.wideMasses x = .ofReal (massOf (wideList r) (r.t₁ + 3) x) ∧
  Row.signed r.narrowMasses x = .ofReal (massOf (narrowList r) 63 x)

variable (μ : PMF ℤ) (v V Δ : ℝ)
/-- The log-ratio at one place. -/
def ratioAt (n x : ℤ) : ℝ := -(2 * Δ * (x * n) + n ^ 2) / (2 * v * Δ ^ 2)
/-- The smoothed table at one place. -/
def plainAt (o : ℝ) (z : ℤ) : ℝ≥0∞ := mean μ fun x => gauss √V (Δ * x + o) z
/-- The same, tilted and shifted. -/
def tiltedAt (n : ℤ) (o : ℝ) (z : ℤ) : ℝ≥0∞ := mean μ fun x => .ofReal (exp (ratioAt v Δ n x)) * gauss √V (Δ * x + o) (z - n)
def totalAt (n : ℤ) : ℝ := (mean μ fun x => .ofReal (exp (ratioAt v Δ n x))).toReal
/-- The excess of the moment at one place is at most `b` times the square of the shift. -/
def OnePlace (b : ℝ) : Prop := ∀ (n : ℤ) (o : ℝ), |n| ≤ 196 →
  ∑' z, tiltedAt μ v V Δ n o z ^ (256 : ℝ) / plainAt μ V Δ o z ^ (255 : ℝ) ≤ .ofReal (1 + 256 * (totalAt μ v Δ n - 1) + b * n ^ 2)
/-- The bound at one place, for both tables of each row. -/
def Places : Prop := ∀ r : Row, OnePlace (Row.signed r.wideMasses) r.v₁ r.smooth₁ r.step₁ (bits 82.7) ∧
  OnePlace (Row.signed r.narrowMasses) r.v₂ r.smooth₂ r.step₂ (bits 81)

end MoulinTables.Moment
