import Glaze.Statement.Latent
import Pingo.Coin.Statement.Rows
import JointTest.Statement.Mix

/-! # Pingo: the score on the grid (step 7, lemma 7 (b))

A signer holds the real padded score `θ̂` of Glaze and must send an integer in the unit `δ = ln 2/256`. It adds a small
*dither* `ν` to `θ̂/δ` and rounds the sum `Y` up with the chance `(e^{δ (Y - ⌊Y⌋)} - 1)/(e^δ - 1)`, and down otherwise. This
chance keeps the mean of `e^{δ n}`, which is all that the rejection step reads, and a constant in the dither does the same
for `e^{δ ν}`. So the integer score serves as well as the real one.

**Model.** The three coins of the step are exact uniform reals. A program of a game draws from distributions on countable
types only, so `mix` gives the distribution of a discrete value that is computed from a real draw. -/
noncomputable section
namespace Pingo.Scores
open MeasureTheory ProbabilityTheory Real Common Glaze JointTest Pingo.Coin

/-- The uniform distribution on `[a, b)`. -/
def even (a b : ℝ) : Measure ℝ := volume[|Set.Ico a b]

/-- The coins of step 7: two values uniform on `[-2⁻¹¹, 2⁻¹¹)` for the dither, and one uniform on `[0, 1)` for the rounding. -/
def coins : Measure ((ℝ × ℝ) × ℝ) := ((even (-2⁻¹ ^ 11) (2⁻¹ ^ 11)).prod (even (-2⁻¹ ^ 11) (2⁻¹ ^ 11))).prod (even 0 1)

/-- `c_ν = (2/δ) ln(sinh ϑ/ϑ)` at `ϑ = 2⁻¹¹ δ`. -/
def offset : ℝ := 2 / delta * log (sinh (2⁻¹ ^ 11 * delta) / (2⁻¹ ^ 11 * delta))

/-- The dither `ν = ν₁ + ν₂ - c_ν`, in units. -/
def nu (x : ℝ × ℝ) : ℝ := x.1 + x.2 - offset

/-- The chance to round up at the fraction `x`. -/
def up (x : ℝ) : ℝ := (exp (delta * x) - 1) / (exp delta - 1)

/-- `Y` rounded to an integer by the coin `w`. -/
def toGrid (Y w : ℝ) : ℤ := ⌊Y⌋ + if w < up (Int.fract Y) then 1 else 0

/-- The score `n`, from `θ̂` in nats and the coins. -/
def score (θ : ℝ) (x : (ℝ × ℝ) × ℝ) : ℤ := toGrid (θ / delta + nu x.1) x.2

/-- The distribution of the score, given `θ̂`. -/
def scoreLaw (θ : ℝ) : PMF ℤ := mix coins fun x => pure (score θ x)

/-- `π₁`, the distribution of a score whose `θ̂` is normal with mean `-B²/2` and variance `B²`. -/
def pi1 (B : ℝ) : PMF ℤ := mix (gaussianReal (-B ^ 2 / 2) (B ^ 2).toNNReal) scoreLaw

/-- **The dither.** The mean of `e^{δ ν}` is one, and the constant lies between `2^-32.2` and `2^-32`. -/
def Dither : Prop := ∫ x, exp (delta * nu x.1) ∂coins = 1 ∧ (2 : ℝ) ^ (-32.2 : ℝ) < offset ∧ offset < 2⁻¹ ^ 32

/-- **Step 7 in exact form.** For all coins in their ranges the score lies within `1.001 δ` of `θ̂`, and so does each score of
positive mass. The mean of `e^{δ n}` is `e^θ̂`. For fixed coins the score does not fall when `θ̂` rises. -/
def Rounding : Prop := ∀ θ : ℝ,
  (∀ x : (ℝ × ℝ) × ℝ, |x.1.1| ≤ 2⁻¹ ^ 11 → |x.1.2| ≤ 2⁻¹ ^ 11 → |delta * score θ x - θ| < 1.001 * delta) ∧
  (∀ n ∈ (scoreLaw θ).support, |delta * n - θ| < 1.001 * delta) ∧
  mean (scoreLaw θ) (fun n => .ofReal (exp (delta * n))) = .ofReal (exp θ) ∧
  ∀ x θ', θ ≤ θ' → score θ x ≤ score θ' x

/-- **Lemma 7 (b).** With an uncut latent and `‖κ c‖ ≤ B`, the score has the distribution `π₁`, which reads `B` alone: no key,
no `κ` and no challenge. The mean of `e^{δ n}` under `π₁` is one. -/
def ScoreLaw : Prop := (∀ (d m : ℕ) (P : Party d m), ‖P.kc‖ ≤ P.len →
    mix (stdGaussian (Vec (m + 1))) (fun g => scoreLaw (P.padded g)) = pi1 P.len) ∧
  ∀ B : ℝ, mean (pi1 B) (fun n => .ofReal (exp (delta * n))) = 1

end Pingo.Scores
