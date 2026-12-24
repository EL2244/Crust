import Ml87.Glaze.JointTest.Statement.Mix
import Glaze.Statement.KeyCheck
import Ml87.Glaze.Common.Lattice
import Ml87.Glaze.Common.Smoothing.Statement
-- A copy of `JointTest.Statement.Nonce` at the constants of ML-DSA-87, cut to what is used here.
/-! # The nonce of a padded latent, on the integers (Lemma 2 (c) and (d) of proofs/glaze.md)

Given its latent `g`, an honest signer draws its nonce `y` from the discrete Gaussian on the integer vectors with centre
`X κ⁻¹ g₀` and covariance `Σ - X κ⁻² Xᵀ`, given that the image `[A | I] y` has no coefficient `q - 1`. Its padded score is
`θ̂ = -⟨k, g⟩ - B²/2`. With an uncut latent, the nonce has the weights of `N(0, Σ)`, and the padded score is the true log-ratio
`θ(y)` of Gaussian rejection plus independent normal noise (`PaddedNonce`). The image is nearly uniform whatever the latent is
(`ImageFlat`). `PaddedNonce`, `ImageFlat` and `CosetMass` read no constant of ML-DSA-87 and are the statements of the source. The claims in the last section fix the
shape 8 by 7, cells of 11 bits and the width 941.

**Model.** Exact draws. The lemmas read the lattice through one premise, `Images.Smooth`: on each coset, the normal densities
with the covariance of the noise sum to the share of a coset within `1 ± η`, for each real centre. They hold for any map from
integer vectors to a finite set of images. `Smoothing` proves the premise for `[A | I]` from even cosets at two fixed widths
(`Smoothing.Even` of `Ml87/Glaze/Common/Smoothing`), `GoodMatrices` counts the matrices that have them, and `Checks` joins this with the key check. Section 6.2
of proofs/rime.md calls a matrix good by a sum over the dual lattice, from which even cosets follow by Poisson summation. The key check is
read in real arithmetic. That an integer program implies it is no part of this file. Shares are over all matrices, and nothing is claimed of those that a fixed
ExpandA reaches. `Witness/Nonce` meets the premises on one row, and `Witness/Smoothing` shows that even cosets fail at 874 in place of 941. -/
noncomputable section
namespace JointTest
open MeasureTheory ProbabilityTheory Real Finset Classical Glaze
open Common hiding Vec
open scoped Matrix ENNReal
variable {d m : ℕ} {W : Type}

/-- `φ_S(x)`, the density of the centred normal distribution with covariance `S`. -/
def normal (S : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : ℝ := exp (-Lattice.form S⁻¹ x / 2) / √((2 * π) ^ d * S.det)

/-- What the lemmas read of the matrix. -/
structure Images (d : ℕ) (W : Type) where
  /-- The image of a nonce. A coset is the set of nonces with one image. -/
  image : (Fin d → ℤ) → W
  /-- `𝒢₀`, the images that a signer keeps. -/
  good : Finset W
  /-- The share of one coset, `q⁻²⁰⁴⁸`. -/
  share : ℝ

/-- The sum of `φ_S` over each coset, shifted by any real centre, lies in `(1 ± η)` times the share of a coset. -/
def Images.Smooth (I : Images d W) (S : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) : Prop :=
  0 < I.share ∧ I.good.Nonempty ∧ ∀ (u : Fin d → ℝ) (w : W),
    let s : ℝ≥0∞ := ∑' y, if I.image y = w then .ofReal (normal S fun i => y i - u i) else 0
    .ofReal ((1 - η) * I.share) ≤ s ∧ s ≤ .ofReal ((1 + η) * I.share)

/-- `e_s = (1 + η)/(1 - η)`, the smoothing factor. -/
def smoothFactor (η : ℝ) : ℝ := (1 + η) / (1 - η)

/-- `Σ - X κ⁻² Xᵀ`, the covariance of the nonce given the latent. -/
def noise (P : Party d m) : Matrix (Fin d) (Fin d) ℝ := P.cov - P.lift * P.liftᵀ

/-- The premises on an honest signer and its challenge: those of the padded latent, `‖κ c‖ ≤ B` among them, and a noise that
is positive definite and smooths the cosets. -/
def Honest (I : Images d W) (η : ℝ) (P : Party d m) : Prop := P.Ok ∧ (noise P).PosDef ∧ I.Smooth (noise P) η

/-- The nonce, given the latent `g`. It reads no challenge. -/
def nonceLaw (I : Images d W) (P : Party d m) (g : Vec (m + 1)) : PMF (Fin d → ℤ) :=
  given (Lattice.gaussMat (noise P)⁻¹ (P.lift *ᵥ (Party.head g).ofLp)) fun y => I.image y ∈ I.good

/-- One factor of `𝒬`: the nonce on the coset of `w`, with the weights `φ_Σ(y + c x)`. -/
def onCoset (I : Images d W) (P : Party d m) (w : W) : PMF (Fin d → ℤ) :=
  given (Lattice.gaussMat P.cov⁻¹ (-P.shift.ofLp)) fun y => I.image y = w

/-- **Lemma 2 (c), for any function `ψ` of the padded score.** With an uncut latent, the mean of `ψ(θ̂)` on the event that the
nonce is `y` is `φ_Σ(y) q²⁰⁴⁸/|𝒢₀|` times the mean of `ψ(θ(y) + s)` for `s` normal with mean `-D²/2` and variance `D² ≥ 0`, within
`(1 ± η)⁻¹`, for each `y` with its image in `𝒢₀`. The masses of the nonce are measurable in the latent. -/
def PaddedNonce : Prop := ∀ (d m : ℕ) (W : Type) [Finite W] (I : Images d W) (η : ℝ) (P : Party d m), η < 1 → Honest I η P →
  0 ≤ P.gap ∧ (∀ y, Measurable fun g => nonceLaw I P g y) ∧
  ∀ ψ : ℝ → ℝ≥0∞, Measurable ψ → ∀ y, I.image y ∈ I.good →
    let t := ∫⁻ g, nonceLaw I P g y * ψ (P.padded g) ∂stdGaussian (Vec (m + 1))
    let x := .ofReal (normal P.cov (fun i => y i) / (I.share * #I.good)) *
      ∫⁻ s, ψ (P.trueScore (WithLp.toLp 2 fun i => y i) + s) ∂gaussianReal (-P.gap / 2) P.gap.toNNReal
    .ofReal (1 + η)⁻¹ * x ≤ t ∧ t ≤ .ofReal (1 - η)⁻¹ * x

/-- **Lemma 2 (d).** Given any latent, the image is within `e_s` of uniform on `𝒢₀`, in both orders. -/
def ImageFlat : Prop := ∀ (d m : ℕ) (W : Type) [Finite W] (I : Images d W) (η : ℝ) (P : Party d m) (g : Vec (m + 1))
  (some : I.good.Nonempty), η < 1 → (noise P).PosDef → I.Smooth (noise P) η →
  RatioLe (.ofReal (smoothFactor η)) ((nonceLaw I P g).map I.image) (.uniformOfFinset I.good some) ∧
  RatioLe (.ofReal (smoothFactor η)) (.uniformOfFinset I.good some) ((nonceLaw I P g).map I.image)

/-- **The masses of `𝒬`.** For an honest signer the covariance `Σ` smooths the cosets too. So each coset has a normaliser `N` in
`(1 ± η)` times its share, and a nonce on it has the mass `φ_Σ(y + c x)/N`. -/
def CosetMass : Prop := ∀ (d m : ℕ) (W : Type) [Finite W] (I : Images d W) (η : ℝ) (P : Party d m), η < 1 → Honest I η P →
  I.Smooth P.cov η ∧ ∀ w, ∃ N : ℝ, (1 - η) * I.share ≤ N ∧ N ≤ (1 + η) * I.share ∧
    ∀ y, onCoset I P w y = if I.image y = w then .ofReal (normal P.cov (fun i => y i + P.shift i) / N) else 0

/-! ## The matrix and the key check of ML-DSA-87 -/

/-- The two parts of a vector of fifteen polynomials: the first seven and the last eight. -/
def parts {S : Type} (y : Fin (15 * 256) → S) : Common.Vec 7 S × Common.Vec 8 S :=
  (fun i => y ⟨i, by omega⟩, fun i => y ⟨7 * 256 + i, by omega⟩)

/-- The images under `[A | I]` modulo `q`, where a signer keeps those with no coefficient `q - 1`. -/
def images (A : Mat) : Images (15 * 256) (Common.Vec 8 Fq) :=
  ⟨fun y => image A (parts y), {w | ∀ i, w i ≠ -1}, (q : ℝ)⁻¹ ^ 2048⟩

/-- The diagonal covariance with the deviation `σ₁` on the first part and `σ₂` on the second. -/
def twoWidths (σ₁ σ₂ : ℝ) : Matrix (Fin (15 * 256)) (Fin (15 * 256)) ℝ :=
  Matrix.diagonal fun i => if i.val < 7 * 256 then σ₁ ^ 2 else σ₂ ^ 2

/-- The cells of an image: `[0, q - 1)` is cut into 2,048 intervals of 4,092 values. -/
def cells (w : Common.Vec 8 Fq) : Pad 11 := fun i => ((w i).val / 4092 : ℕ)

/-- **Even cosets at two widths give smoothing for each covariance above them** (Rime's lemma 3 (a)). -/
def Smoothing : Prop := ∀ (η σ₁ σ₂ : ℝ) (A : Mat) (S : Matrix (Fin (15 * 256)) (Fin (15 * 256)) ℝ), 0 < σ₁ → 0 < σ₂ → η < 1 →
  Smoothing.Even η σ₁ σ₂ A → (S - twoWidths σ₁ σ₂).PosSemidef → S.PosDef ∧ (images A).Smooth S η

/-- **All but `2⁻²⁹⁰` of the matrices have even cosets** at the widths `√32 · 941` and 941, with the error `2⁻¹¹⁰` (Rime's lemma
3 (c), at ML-DSA-87). -/
def GoodMatrices : Prop := Smoothing.Mostly (√32 * 941) 941 290 110

/-- **The cells of a uniform image in `𝒢₀` are uniform.** -/
def CellsUniform : Prop := ∀ (A : Mat) (some : (images A).good.Nonempty),
  (PMF.uniformOfFinset _ some).map cells = unif (Pad 11)

/-- **`𝒬` on pairs.** For a covariance with two widths, a factor of `𝒬` is a pair with independent Gaussian coefficients around
`-c x`, given its image. -/
def CosetPairs : Prop := ∀ (m : ℕ) (A : Mat) (s₁ s₂ : ℝ) (P : Party (15 * 256) m) (w : Common.Vec 8 Fq), 1 ≤ s₁ → 1 ≤ s₂ →
  P.cov = twoWidths s₁ s₂ → (onCoset (images A) P w).map parts =
    given (indep₂ (fun i => gauss s₁ (-(parts P.shift.ofLp).1 i)) fun i => gauss s₂ (-(parts P.shift.ofLp).2 i))
      fun y => image A y = w

/-- The part of Glaze's key check that these lemmas read: the two lower bounds on `κ` and the first inequality. -/
def Passes {r : ℕ} (R : Checked r) (τ A : ℝ) : Prop :=
  SelfAdjoint R.kappa ∧ (∀ j, (2 : ℝ)⁻¹ ^ 10 ≤ (value R.kappa j).re) ∧ (∀ j, R.load j / (1 - R.reserve) ≤ R.kappaSq j) ∧
  τ * avg R.kappaSq + A * sd R.kappaSq ≤ R.len ^ 2

/-- **The premises on an honest signer, from the matrix and the key check.** Let the cosets be even at the widths `σ₁` and `σ₂`,
and let `ω² Σ₀` lie above these widths. Then a rest that passes the key check is honest at each admissible challenge, and
`D² = B² - ‖c x‖²_Σ` is at least `ω² B²`. The game reads `Fit`, which gives `Admissible 60 54.9` (`JointTest.fitAdmissible` in `Tops/Core`). -/
def Checks : Prop := ∀ (η σ₁ σ₂ τ a : ℝ) (A : Mat) (R : Checked 15) (c : Elt), 0 < σ₁ → 0 < σ₂ → η < 1 →
  Smoothing.Even η σ₁ σ₂ A → R.InRange → (∀ p, (if p.val < 7 then σ₁ else σ₂) ^ 2 ≤ R.reserve * R.dev p ^ 2) →
  Passes R τ a → Admissible τ a c →
  Honest (images A) η (R.party c) ∧ R.reserve * R.len ^ 2 ≤ (R.party c).gap

end JointTest
