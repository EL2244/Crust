import Glaze.Finer.Game.Statement.KeyWeights
import Glaze.Finer.Game.Rate.Proof.Load
-- A copy of `Glaze.Game.Rate.Proof.RampNumbers` for cells of 11 bits and more signers.
/-! # The variance of a rest, the steps of its rounding, and their prices, as rationals -/
namespace Glaze.Game
open Finset

/-- The steps of rounding: a number of holders, the signers among them, and the odd number by which the unit falls. -/
def levels : List ((ℕ × ℕ × ℕ) × List ((ℕ × ℕ) × ℕ)) := [
  ((17, 25, 18), [((5, 3), 59), ((5, 2), 55)]),
  ((13, 19, 13), [((4, 2), 27), ((2, 2), 13)]),
  ((17, 25, 25), [((5, 5), 55), ((8, 8), 17)]),
  ((13, 19, 19), [((3, 3), 31), ((2, 2), 13)]),
  ((5, 7, 5), [((1, 1), 5), ((2, 2), 3), ((2, 1), 3)]),
  ((5, 7, 6), [((2, 1), 5), ((2, 2), 3), ((1, 1), 3)]),
  ((5, 7, 7), [((1, 1), 5), ((2, 2), 5)])]

namespace Row
variable (ρ : Row)
def levels : List ((ℕ × ℕ) × ℕ) := (Game.levels.lookup (ρ.T, ρ.N, ρ.T')).getD []
/-- The weight of a group that has an estimate, over the unit. -/
def part (g a : ℕ) : ℚ := if (ρ.groups[g - 1]?).isSome then ρ.weight g a / ρ.Q else 0
/-- What the rest leaves of a piece with `k` holders among the signers. -/
def left (k : ℕ) : ℚ := ((ρ.D / k : ℕ) - ∑ a ∈ range k, ∑ b ∈ range (ρ.m - k + 1),
  (k - 1).choose a * (ρ.m - k).choose b * ρ.part (a + b + 1) (a + 1)) / ρ.D
/-- The variance of a rest before rounding, in units of `ρ²`. -/
def restVar : ℚ := ∑ a ∈ range ρ.T', ∑ b ∈ range (ρ.N - ρ.T' + 1), (ρ.T' - 1).choose a * (ρ.N - ρ.T').choose b *
  ((if a + b + 1 = ρ.m then ρ.left (a + 1) ^ 2 * ρ.α else 0) + (ρ.part (a + b + 1) (a + 1) / ρ.D) ^ 2 * (ρ.groups[a + b]?).getD ρ.α)
/-- The draws with `x.1` holders and `x.2` signers among them, which are pieces at `m` holders and noises otherwise: their number, their variance,
and their weights in the rounded sum and in the rest. -/
def count (x : ℕ × ℕ) : ℕ := ∑ a ∈ range ρ.T', ∑ b ∈ range (ρ.N - ρ.T' + 1), (ρ.T' - 1).choose a * (ρ.N - ρ.T').choose b *
  if (a + b + 1, a + 1) = x then 1 else 0
def kindVar (x : ℕ × ℕ) : ℚ := if x.1 = ρ.m then ρ.α else (ρ.groups[x.1 - 1]?).getD ρ.α
def kindCut (x : ℕ × ℕ) : ℚ := if x.1 = ρ.m then (ρ.D / x.2 : ℕ) - ρ.D * ρ.left x.2 else ρ.part x.1 x.2
def kindRest (x : ℕ × ℕ) : ℚ := if x.1 = ρ.m then ρ.left x.2 else -ρ.part x.1 x.2 / ρ.D
/-- The variance that the steps add. -/
def roundVar : ℕ → List ((ℕ × ℕ) × ℕ) → ℚ
  | _, [] => 0
  | M, x :: l => 1001 / (12000 * (M * ρ.D) ^ 2) + roundVar (M * x.2) l
def rampV₁ : ℚ := ρ.width.1 ^ 2 * ρ.restVar + ρ.roundVar 1 ρ.levels
def rampV₂ : ℚ := ρ.width.2 ^ 2 * ρ.restVar + ρ.roundVar 1 ρ.levels
/-- The terms of the generating function. -/
def rampA : ℚ := 256 * ρ.rampV₁ / ρ.var₁
def rampB : ℚ := 256 * ρ.rampV₂ / ρ.var₂
end Row

namespace Rate
/-- The squared width at which a draw is smoothed: tilt `μ`, weight `w`, variance `s`. -/
def smooth (μ w s : ℚ) (q : ℕ) : ℚ := s / (q ^ 2 * (1 + 2 * μ * (w ^ 2 * s)))
/-- The price of a step on one coefficient. -/
def price (μ w s d : ℚ) (q : ℕ) : ℚ :=
  spill (smooth μ w s q) + (μ * (1 / 1000 + 1 / q ^ 2) / (12 * d ^ 2) + μ ^ 2 / (32 * d ^ 4))
def Priced (μ w s d : ℚ) (q : ℕ) : Prop := 2 * μ * (1001 / (12000 * d ^ 2)) ≤ 1 / 1000 ∧ Spills (smooth μ w s q)
instance (μ w s d : ℚ) (q : ℕ) : Decidable (Priced μ w s d q) := by unfold Priced; infer_instance

variable (ρ : Row) (μ₁ μ₂ : ℚ)
def cost : ℕ → List ((ℕ × ℕ) × ℕ) → ℚ
  | _, [] => 0
  | M, x :: l => let w := ρ.kindRest x.1; let s := ρ.kindVar x.1
    1280 * price μ₁ w (s * ρ.width.1 ^ 2) (M * ρ.D) x.2 + 1536 * price μ₂ w (s * ρ.width.2 ^ 2) (M * ρ.D) x.2 + cost (M * x.2) l
def ok : ℕ → List ((ℕ × ℕ) × ℕ) → Bool
  | M, [] => decide (M = ρ.Q)
  | M, x :: l => let w := ρ.kindRest x.1; let s := ρ.kindVar x.1; let n := ρ.count x.1; let p := M * ρ.kindCut x.1 * x.2
    decide (x.1 ≠ (0, 0) ∧ 0 < n ∧ x.1 ∉ l.map (·.1) ∧ x.2 % 2 = 1 ∧ p.den = 1 ∧ Int.gcd p.num x.2 = 1 ∧
      Priced μ₁ w (s * ρ.width.1 ^ 2) (M * ρ.D) x.2 ∧ Priced μ₂ w (s * ρ.width.2 ^ 2) (M * ρ.D) x.2) && ok (M * x.2) l

/-- What the proof reads of a row, at the tilt `m/b` and for the factor `C`. -/
def Ramp (m C : ℚ) : Prop := let μ₀ := m / ρ.rampB; let E := ρ.α * ρ.width.2 ^ 2 / (1 + m)
  (0 < ρ.T ∧ ρ.T ≤ ρ.N) ∧ 0 < ρ.D ∧ 0 < ρ.Q ∧ (0 < ρ.α ∧ (∀ a ∈ ρ.groups, ρ.α ≤ a) ∧ ρ.α ≤ ρ.α₀.getD ρ.α) ∧
  0 < ρ.rampB ∧ ρ.rampA ≤ ρ.rampB ∧ ok ρ (128 * μ₀ / ρ.var₁) (128 * μ₀ / ρ.var₂) 1 ρ.levels = true ∧ 0 ≤ m ∧ 0 ≤ C ∧ Spills E ∧
  Common.Spectrum.unit ≤ C * Common.Spectrum.expLo (-(cost ρ (128 * μ₀ / ρ.var₁) (128 * μ₀ / ρ.var₂) 1 ρ.levels + 2816 * 2 ^ (ρ.N + 1) * spill E))
instance (m C : ℚ) : Decidable (Ramp ρ m C) := by unfold Ramp; infer_instance

end Rate
end Glaze.Game
