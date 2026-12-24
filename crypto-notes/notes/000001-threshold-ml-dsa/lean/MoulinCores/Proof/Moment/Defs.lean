import MoulinCores.Statement.Test
import MoulinCores.Proof.Table.Magnitudes

/-! # The moment of the tilted table: one place -/
noncomputable section
namespace MoulinCores.Moment
open Common Common.Gauss Finset Real
open scoped ENNReal

/-- The log-ratio at one place. -/
def ratioAt (k : ℕ) (n x : ℤ) : ℝ := -(2 * stepSize k * (x * n) + n ^ 2) / (18 * stepSize k ^ 2)
/-- The smoothed table at one place. -/
def plainAt (k : ℕ) (o : ℝ) (z : ℤ) : ℝ≥0∞ := mean entry fun x => gauss √(smoothing k) (stepSize k * x + o) z
/-- The same, tilted and shifted. -/
def tiltedAt (k : ℕ) (n : ℤ) (o : ℝ) (z : ℤ) : ℝ≥0∞ :=
  mean entry fun x => .ofReal (exp (ratioAt k n x)) * gauss √(smoothing k) (stepSize k * x + o) (z - n)
def totalAt (k : ℕ) (n : ℤ) : ℝ := (mean entry fun x => .ofReal (exp (ratioAt k n x))).toReal
/-- The bound at one place: the excess of the moment is at most a multiple of the square of the shift. -/
def OnePlace : Prop := ∀ (k : ℕ) (n : ℤ) (o α : ℝ), Scale k → |n| ≤ 196 → 2 ≤ α → α ≤ 1024 →
  ∑' z, tiltedAt k n o z ^ α / plainAt k o z ^ (α - 1) ≤
    .ofReal (1 + α * (totalAt k n - 1) + (α * n / stepSize k) ^ 2 * (0.3638 / 2 ^ 71))

/-! ## In units of the step -/
/-- The weight of a grid point at the distance `u` from the centre that the noise leaves: the variance is `153/107`. -/
def bell (u : ℝ) : ℝ := exp (-(107 / 306 * u ^ 2))
/-- The mass of the table over the Gaussian weight. -/
def wt (x : ℤ) : ℝ := mass x * exp (x ^ 2 / 18)
/-- The smoothed ripple of the table. -/
def ripple (t : ℝ) : ℝ := ∑ x ∈ Icc (-28 : ℤ) 28, wt x * bell (x - t)
def excess (t : ℝ) : ℝ := exp t - 1 - t
/-- A step of `n` to the left changes the ripple by a factor between `exp (-n dn)` and `exp (n up)`. -/
def Slopes (m up dn : ℝ) : Prop := ∀ n : ℝ, 0 < n → n ≤ 1 / 100 →
  exp (-(n * dn)) * ripple m ≤ ripple (m - n) ∧ ripple (m - n) ≤ exp (n * up) * ripple m
/-- The price of such slopes, over the square of the order times the step. -/
def price (up dn : ℝ) : ℝ := max (excess (9.81 * (up + 1 / 2 ^ 100)) / 9.81 ^ 2) ((dn + 1 / 2 ^ 100) ^ 2 / 2)
def Costs (m b : ℝ) : Prop := ∃ up dn, 0 ≤ up ∧ 0 ≤ dn ∧ Slopes m up dn ∧ exp (-(107 / 1620 * m ^ 2)) * ripple m * price up dn ≤ b
/-- A bound on the costs at all points whose size lies in `I`, with the sum `K` over the spacing on each fine grid. -/
def Cover (I : Set ℝ) (K : ℝ) : Prop := ∃ f : ℝ → ℝ, (∀ m, 0 ≤ f m) ∧ (∀ m, |m| ∈ I → Costs m (f m)) ∧
  ∀ s c : ℝ, s ≠ 0 → |s| ≤ 1 / 24000 → ∑' z : ℤ, ENNReal.ofReal (f (s * z + c)) ≤ .ofReal (K / |s|)

end MoulinCores.Moment
