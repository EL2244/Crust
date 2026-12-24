import Pingo.Scores.Statement.Shells
import Pingo.Scores.Statement.Rounding
import JointTest.Statement.Nonce

/-! # Pingo: the nonce and the score of one signer (lemma 7 (c), and one factor of lemma 9 (b))

Given its latent `g`, an honest signer draws its nonce `y` on the integers as in Glaze, and rounds its padded score `θ̂` to the
grid. Weighted by `e^{δ n}`, the nonce has the weights of a Gaussian around `-c x`. A single response `y + c x` on the integers still
shows `c x` modulo the lattice. Only the sum of the responses is nearly free of the key, given `t` and a known vector. This is a step in the
proof on the game on attempts, from its premises `sums` and `even`.

**Model.** Exact draws. The nonce, the premise `Honest` on a signer and its challenge, part (d) of the lemma (`ImageFlat`,
`CellsUniform`) and the step from a good matrix and the key check to `Honest` (`GoodMatrices`, `Checks`) are those of
`JointTest`. The claim `Meets` ties them to the rows, with `η = 2⁻¹¹⁰` and `B = B̃/ϖ`. `RealNonce` is part (c) for a nonce with real coefficients, where no normaliser
occurs. -/
noncomputable section
namespace Pingo.Scores
open MeasureTheory ProbabilityTheory Real Finset Classical Glaze JointTest Pingo.Coin
open Common hiding Vec
open scoped Matrix ENNReal
variable {d m : ℕ} {W : Type}

/-- The joint distribution of nonce and score, for a latent with the distribution `μ`. -/
def signer (I : Images d W) (P : Party d m) (μ : Measure (Vec (m + 1))) : PMF ((Fin d → ℤ) × ℤ) :=
  mix μ fun g => do pure (← nonceLaw I P g, ← scoreLaw (P.padded g))

/-- The distribution of the score given the nonce `y`. It reads the key, so it serves steps between games and no simulator. The
protocol holds the real draws as distributions (`JointTest.look`), and `Meets` ties these to `signer`. -/
def scoreGiven (I : Images d W) (P : Party d m) (μ : Measure (Vec (m + 1))) (y : Fin d → ℤ) : PMF ℤ :=
  (given (signer I P μ) fun x => x.1 = y).map Prod.snd

/-- **The real latent need not be kept.** To draw the nonce first, and the score given the nonce at any later challenge, gives
the joint distribution of both. Its masses are means over the latent. This covers nonce and score alone, as they show once the
masks have taken the other entries out of leaves and proofs. -/
def Lazy : Prop := ∀ (d m : ℕ) (W : Type) [Finite W] (I : Images d W) (η : ℝ) (P : Party d m) (c : Vec m)
  (μ : Measure (Vec (m + 1))) [IsProbabilityMeasure μ], η < 1 → (noise P).PosDef → I.Smooth (noise P) η →
  ((drawn I P μ).bind fun y => (scoreGiven I (atChallenge P c) μ y).map fun n => (y, n)) = signer I (atChallenge P c) μ ∧
  ∀ y n, signer I P μ (y, n) = ∫⁻ g, nonceLaw I P g y * scoreLaw (P.padded g) n ∂μ

/-- **Lemma 7 (c).** With an uncut latent, the mean of `e^{δ n}` on the event that the nonce is `y` is `φ_Σ(y + c x) q¹⁵³⁶/|𝒢₀|`
within `(1 ± η)⁻¹`, for each `y` with its image in `𝒢₀`. -/
def TiltedNonce : Prop := ∀ (d m : ℕ) (W : Type) [Finite W] (I : Images d W) (η : ℝ) (P : Party d m), η < 1 → Honest I η P →
  ∀ y, I.image y ∈ I.good →
    let t : ℝ≥0∞ := ∑' n : ℤ, signer I P (stdGaussian _) (y, n) * .ofReal (exp (delta * n))
    .ofReal (tilted I P y / (1 + η)) ≤ t ∧ t ≤ .ofReal (tilted I P y / (1 - η))

/-- **Lemma 7 (c), for a real nonce.** With an uncut latent and normal noise, the nonce weighted by `e^{δ n}` is normal around
`-c x` with covariance `Σ`, exactly. -/
def RealNonce : Prop := ∀ (d m : ℕ) (P : Party d m), P.Ok →
  (((stdGaussian (Vec (m + 1))).prod ((multivariateGaussian 0 (noise P)).prod coins)).withDensity
      fun x => .ofReal (exp (delta * score (P.padded x.1) x.2.2))).map (fun x => P.nonce x.1 x.2.1) =
    multivariateGaussian (-P.shift) P.cov

/-- The latent has a density of at most `e` times the standard normal one. Lemma 7 (a) gives this for every rotation and shift,
with `e = e_c`, and with `e = e_c (1 + 2⁻¹¹⁰)` under the floor on the radius. -/
def Bounded (e : ℝ) (μ : Measure (Vec (m + 1))) : Prop :=
  IsProbabilityMeasure μ ∧ μ ≤ ENNReal.ofReal e • stdGaussian (Vec (m + 1))

/-- The mass of the uniform distribution on `𝒢₀`. -/
def evenMass (I : Images d W) (w : W) : ℝ≥0∞ := if w ∈ I.good then (#I.good : ℝ≥0∞)⁻¹ else 0

/-- **One signer in lemma 9 (b).** Nonce and score have at most `e` times their masses under the uncut latent. Image and score have
at most `e e_s` times the masses of a uniform image in `𝒢₀` and an independent score from `π₁`. -/
def OneSigner : Prop := ∀ (d m : ℕ) (W : Type) [Finite W] (I : Images d W) (η e : ℝ) (P : Party d m)
  (μ : Measure (Vec (m + 1))), η < 1 → Honest I η P → Bounded e μ →
  RatioLe (.ofReal e) (signer I P μ) (signer I P (stdGaussian _)) ∧
  ∀ w n, (signer I P μ).map (fun x => (I.image x.1, x.2)) (w, n) ≤
    .ofReal (e * smoothFactor η) * evenMass I w * pi1 P.len n

end Pingo.Scores
