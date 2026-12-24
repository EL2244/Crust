import Glaze.Game.Statement.KeyWeights
import Glaze.Game.Rate.Proof.Load
/-! # The variance of a rest at `T < N`, the steps of its rounding, and their prices, as rationals -/
namespace Glaze.Game
open Finset

/-- The steps of rounding: the size of a group, its signers, and the odd number by which the unit falls. -/
def levels : List ((ℕ × ℕ) × List ((ℕ × ℕ) × ℕ)) := [
  ((5, 7), [((1, 1), 5), ((2, 2), 3), ((2, 1), 3)]),
  ((6, 9), [((1, 1), 11), ((3, 1), 7), ((3, 2), 7)]),
  ((7, 10), [((2, 1), 7), ((3, 2), 7), ((3, 3), 7)]),
  ((8, 12), [((3, 2), 15), ((3, 3), 13)]),
  ((9, 13), [((3, 3), 13), ((3, 2), 13)]),
  ((11, 15), [((3, 3), 11), ((3, 1), 11)]),
  ((13, 19), [((3, 2), 29), ((6, 1), 11)]),
  ((14, 20), [((4, 1), 27), ((5, 1), 21)])]
/-- The factors on the generating function. -/
def factors : List ((ℕ × ℕ) × ℚ) := [((5, 7), 1.015), ((6, 9), 1.013), ((7, 10), 1.027), ((8, 12), 1.007), ((9, 13), 1.002),
  ((11, 15), 1.001), ((13, 19), 1.001), ((14, 20), 1.002)]

namespace Row
variable (ρ : Row)
def levels : List ((ℕ × ℕ) × ℕ) := (Game.levels.lookup (ρ.T, ρ.N)).getD []
def rampC : ℚ := (factors.lookup (ρ.T, ρ.N)).getD 1
/-- The weight of a group that has an estimate, over the unit. -/
def part (g a : ℕ) : ℚ := if (ρ.groups[g - 1]?).isSome then ρ.weight g a / ρ.Q else 0
/-- What the rest leaves of a piece with `k` holders among the signers. -/
def left (k : ℕ) : ℚ := ((ρ.D / k : ℕ) - ∑ a ∈ range k, ∑ b ∈ range (ρ.m - k + 1),
  (k - 1).choose a * (ρ.m - k).choose b * ρ.part (a + b + 1) (a + 1)) / ρ.D
/-- The variance of a rest before rounding, in units of `ρ²`. -/
def restVar : ℚ := ∑ a ∈ range ρ.T, ∑ b ∈ range (ρ.N - ρ.T + 1), (ρ.T - 1).choose a * (ρ.N - ρ.T).choose b *
  ((if a + b + 1 = ρ.m then ρ.left (a + 1) ^ 2 * ρ.α else 0) + (ρ.part (a + b + 1) (a + 1) / ρ.D) ^ 2 * (ρ.groups[a + b]?).getD 4)
/-- The variance that the steps add. -/
def roundVar : ℕ → List ((ℕ × ℕ) × ℕ) → ℚ
  | _, [] => 0
  | M, x :: l => 1001 / (12000 * (M * ρ.D) ^ 2) + roundVar (M * x.2) l
def rampV₁ : ℚ := 7.2 ^ 2 * ρ.restVar + ρ.roundVar 1 ρ.levels
def rampV₂ : ℚ := 1.475 ^ 2 * ρ.restVar + ρ.roundVar 1 ρ.levels
/-- The terms of the generating function. -/
def rampA : ℚ := 256 * ρ.rampV₁ / ρ.var₁
def rampB : ℚ := 256 * ρ.rampV₂ / ρ.var₂
end Row

namespace Rate
/-- The squared width at which a class is smoothed: tilt `μ`, weight `w`, variance `s`. -/
def smooth (μ w s : ℚ) (q : ℕ) : ℚ := s / (q ^ 2 * (1 + 2 * μ * (w ^ 2 * s)))
def bits (E : ℚ) : ℕ := min 100 (⌊(2 * 9.8696 * E - 1 / 1000) / 0.6931471808⌋₊ - 1)
/-- The price of a step on one coefficient. -/
def price (μ w s d : ℚ) (q : ℕ) : ℚ :=
  1 / 2 ^ bits (smooth μ w s q) + (μ * (1 / 1000 + 1 / q ^ 2) / (12 * d ^ 2) + μ ^ 2 / (32 * d ^ 4))
def Priced (μ w s d : ℚ) (q : ℕ) : Prop := 2 * μ * (1001 / (12000 * d ^ 2)) ≤ 1 / 1000 ∧ 8 ≤ 2 * 9.8696 * smooth μ w s q ∧
  (bits (smooth μ w s q) + 1) * 0.6931471808 + 1 / 1000 ≤ 2 * 9.8696 * smooth μ w s q
instance (μ w s d : ℚ) (q : ℕ) : Decidable (Priced μ w s d q) := by unfold Priced; infer_instance

variable (ρ : Row) (μ₁ μ₂ : ℚ)
def cost : ℕ → List ((ℕ × ℕ) × ℕ) → ℚ
  | _, [] => 0
  | M, x :: l => let w := ρ.part x.1.1 x.1.2 / ρ.D; let s := (ρ.groups[x.1.1 - 1]?).getD 4
    1280 * price μ₁ w (s * 7.2 ^ 2) (M * ρ.D) x.2 + 1536 * price μ₂ w (s * 1.475 ^ 2) (M * ρ.D) x.2 + cost (M * x.2) l
def ok : ℕ → List ((ℕ × ℕ) × ℕ) → Bool
  | M, [] => decide (M = ρ.Q)
  | M, x :: l => let w := ρ.part x.1.1 x.1.2 / ρ.D; let s := (ρ.groups[x.1.1 - 1]?).getD 4; let p := M * ρ.part x.1.1 x.1.2 * x.2
    decide (1 ≤ x.1.2 ∧ x.1.2 ≤ ρ.T ∧ x.1.2 ≤ x.1.1 ∧ x.1.1 - x.1.2 ≤ ρ.N - ρ.T ∧ x.1 ∉ l.map (·.1) ∧ x.2 % 2 = 1 ∧ p.den = 1 ∧
      Int.gcd p.num x.2 = 1 ∧ Priced μ₁ w (s * 7.2 ^ 2) (M * ρ.D) x.2 ∧ Priced μ₂ w (s * 1.475 ^ 2) (M * ρ.D) x.2) && ok (M * x.2) l

/-- What the proof reads of a row, at the tilt `3/(5 b)`. -/
def Ramp (μ₀ : ℚ) : Prop := 0 < ρ.T ∧ ρ.T ≤ ρ.N ∧ ρ.N ≤ 20 ∧ 0 < ρ.D ∧ 0 < ρ.Q ∧ 3 ≤ ρ.α ∧ (∀ a ∈ ρ.groups, 3 ≤ a) ∧ 3 ≤ ρ.α₀.getD 4 ∧
  0 < ρ.rampB ∧ ρ.rampA ≤ ρ.rampB ∧ ok ρ (128 * μ₀ / ρ.var₁) (128 * μ₀ / ρ.var₂) 1 ρ.levels = true ∧
  0 ≤ cost ρ (128 * μ₀ / ρ.var₁) (128 * μ₀ / ρ.var₂) 1 ρ.levels ∧
  1 ≤ ρ.rampC * (1 - (cost ρ (128 * μ₀ / ρ.var₁) (128 * μ₀ / ρ.var₂) 1 ρ.levels + 1 / 10 ^ 20)) ∧ 0 < ρ.rampC
instance (μ₀ : ℚ) : Decidable (Ramp ρ μ₀) := by unfold Ramp; infer_instance
theorem rows_ramp : ∀ ρ ∈ rows.take 8, Ramp ρ (3 / (5 * ρ.rampB)) := by decide +kernel

/-- The terms of the generating function on the eight rows. -/
theorem ramp_terms : (rows.take 8).map (fun ρ => (ρ.rampA, ρ.rampB)) = [
  (209336816939 / 25106833507500000, 3907154341 / 322442251875000),
  (396040860298169 / 37603172906341350000, 44329103383991 / 2883944124268900000),
  (163017203378081 / 13613668305854400000, 54739823789027 / 3119725951939800000),
  (2112430046929177 / 150454488438667968750, 1418481282585043 / 70479000598500000000),
  (1603453909710749 / 104593490436435000000, 1076707489465691 / 48840842012040000000),
  (166326534249553 / 9128136797678250000, 1745109957433 / 68905100682000000),
  (815128234581543493 / 36931156732355712750000, 547349854929894367 / 17350410072543471000000),
  (3157886407813631 / 132284533688283375000, 6361460417681837 / 193285727332960500000)] := by decide +kernel
end Rate
end Glaze.Game
