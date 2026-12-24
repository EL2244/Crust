import Ogive.Proof.Plan.Grid
import Ogive.Proof.Plan.Tables
/-! # The steps to the conditions on the rows and to the bounds in numbers -/
noncomputable section
namespace Ogive.Ints
open Classical Finset Function Common Real
open scoped ENNReal
open Three (Line)

/-! ## One count -/
section
variable (ρ : Row)
def mass (k : ℤ) : ℝ := (ρ.normalCount 1 k).toReal
/-- The standard normal mass from a to b, and the end of the cell k in deviations. -/
def cell (a b : ℝ) : ℝ := ∫ x in a..b, exp (-x ^ 2 / 2) / √(2 * π)
def edge (k : ℤ) : ℝ := (k * ρ.u₁ - (ρ.Λ / 3 + ρ.B ^ 2 / 2)) / ρ.B
/-- The chance that the score lies in the cell k and the dither leaves it there. -/
def stay (k : ℤ) : ℝ :=
  (exp (k * ρ.u₁ - ρ.Λ / 3) * cell (edge ρ k + ρ.B) (edge ρ (k + 1) + ρ.B) - ρ.ϱ * cell (edge ρ k) (edge ρ (k + 1))) / (1 - ρ.ϱ)
/-- The counts under a, with the weight ϱ^k, and the counts from b on have masses under 2^-230. -/
def Outside (a b : ℤ) : Prop := ∑' k, (if k < a then ρ.normalCount 1 k * .ofReal (ρ.ϱ ^ k) else 0) ≤ 1 / 2 ^ 230 ∧
  ∑' k, (if b ≤ k then ρ.normalCount 1 k else 0) ≤ 1 / 2 ^ 230
end
def Closed : Prop := ∀ ρ : Row, 0 < ρ.bnd → ∀ k, mass ρ k = stay ρ k + cell (edge ρ (k - 1)) (edge ρ k) - stay ρ (k - 1)
def Outer : Prop := ∀ ρ : Row, 0 < ρ.bnd → ∀ a b : ℤ, edge ρ a + ρ.B ≤ -18 → 18 ≤ edge ρ (b - 1) → Outside ρ a b
def Holds (t : ℕ × ℕ) (x : ℝ) : Prop := t.1 / 2 ^ t.2 ≤ x ∧ x ≤ (t.1 + 2) / 2 ^ t.2
def Tabled (ρ : Row) (t : Table) : Prop :=
  (∀ i (h : i < t.masses.length), Holds t.masses[i] (mass ρ (t.first + i))) ∧ Outside ρ t.first (t.first + t.masses.length)
/-- Each line with its table. -/
def lines : List (Line × Table) := (Three.rows ++ Three.wider).zip tables
def AllTabled : Prop := ∀ x ∈ lines, Tabled x.1.ρ x.2

/-! ## The figures -/
structure Figures (r : Line) (Ω : ℕ) : Prop where
  range : chance (r.ρ.normalCount 3) (· < r.low) ≤ 1 / 2 ^ 200 ∧ chance (r.ρ.normalCount 3) (r.high < ·) ≤ 1 / 2 ^ 200
  tails : chance (r.ρ.normalCount 2) (· < r.cut) ≤ 1 / 2 ^ 200 ∧ chance (r.ρ.normalCount 2) (r.top < ·) ≤ 1 / 2 ^ 200
  weights : r.ρ.weight 1 r.cut ^ (r.α : ℝ) - 1 < 2 ^ 130 ∧ 1 / 2 ^ 70 < r.ρ.omega r.α r.cut
  rates : 0.008 ≤ r.ρ.rate 1 r.top ∧ 0.008 ≤ r.ρ.rate 3 0
  omega : r.ρ.omega r.α r.cut ≤ Ω / 2 ^ 76
def AllFigures : Prop := ∀ x ∈ lines, Figures x.1 x.2.omega

/-! ## The joins -/
def ToTabled : Prop := Closed → Outer → AllTabled
def ToFigures : Prop := AllTabled → AllFigures
def ToFit : Prop := AllFigures → AllGridded → Three.RowsFit ∧ Three.BitsLost
def ToSampled : Prop := Scored → Drawn → Three.Sampled
def ToThree : Prop := AllFigures → Three.RowsFit → Three.Sampled → Three.Unforgeable → Three.InNumbers
def ToPairs : Prop := Pairs.Losses → Drawn → Pairs.Unforgeable → Pairs.InNumbers
end Ogive.Ints
