import Ml87.Glaze.JointTest.Statement.Nonce
import Ml87.Pingo.Statement.Base.Scores
-- A copy of `Pingo.Scores.Statement.Nonce`, cut to what is used here.
/-! # Pingo: the nonce and the score of one signer, and a bound on the latent -/
noncomputable section
namespace Pingo.Scores
open MeasureTheory ProbabilityTheory Real Finset Classical Glaze JointTest Pingo.Coin
open Common hiding Vec
open scoped Matrix ENNReal
variable {d m : ℕ} {W : Type}

/-- The joint distribution of nonce and score, for a latent with the distribution `μ`. -/
def signer (I : Images d W) (P : Party d m) (μ : Measure (Vec (m + 1))) : PMF ((Fin d → ℤ) × ℤ) :=
  mix μ fun g => do pure (← nonceLaw I P g, ← scoreLaw (P.padded g))

/-- The latent has a density of at most `e` times the standard normal one. Lemma 7 (a) gives this for every rotation and shift,
with `e = e_c`, and with `e = e_c (1 + 2⁻¹¹⁰)` under the floor on the radius. -/
def Bounded (e : ℝ) (μ : Measure (Vec (m + 1))) : Prop :=
  IsProbabilityMeasure μ ∧ μ ≤ ENNReal.ofReal e • stdGaussian (Vec (m + 1))

/-- The mass of the uniform distribution on `𝒢₀`. -/
def evenMass (I : Images d W) (w : W) : ℝ≥0∞ := if w ∈ I.good then (#I.good : ℝ≥0∞)⁻¹ else 0

end Pingo.Scores
