import Glaze.Statement.Latent

/-! # Glaze: the key check

A party's rest `x` is a list of `r` polynomials of `ℝ[X]/(X^256 + 1)`, with `r = 11` for ML-DSA-65. Let `Σ₀` be diagonal,
with the deviation `σ_p` on polynomial `p`, and let the nonce covariance be `Σ = Σ₀ + r₂² I` (`r₂ = 16`). At each complex
root `ζ` of `X^256 + 1` put `Γ(ζ) = Σ_p |x_p(ζ)|²/σ_p²`. The party finds a ring element `κ = κ*`, whose values at the roots
are real, with `κ(ζ) ≥ 2⁻¹⁰` and `κ(ζ)² ≥ Γ(ζ)/(1 - ω²)`. A challenge `c` of squared length `τ` is *admissible* if the root
mean square of `|c(ζ)|² - τ` over the roots is at most `A` (`τ = 49` and `A = 44.76` for ML-DSA-65, `60` and `54.9` for
ML-DSA-87). The rest passes if

  `τ mean(κ²) + A sd(κ²) ≤ B²`  and  `τ mean(Γ) + A sd(Γ) ≤ B² - D₀²`.

The check reads no challenge. By Parseval's identity and the Cauchy-Schwarz inequality it gives, for every admissible
`c`, the bounds `‖κ c‖ ≤ B` and `‖c x‖²_Σ ≤ B² - D₀²`, and the noise of the nonce has a covariance above `ω² Σ₀`
(`KeyCheck`). These are the premises of the padded latent, so the comb's dither has a deviation of at least `D₀` with no
further premise (`CheckedDither`).

**Model.** Real arithmetic. The coefficients of `x`, `κ` and `c` are any reals, so the integer scale and the ranges of
`κ` are not read, and neither is the rounding of the program that runs the check. Each polynomial has a
deviation of its own, which covers the two parts of the nonce and a centred row. The reserve `ω²` is any number in
`[0, 1)`; that `ω² Σ₀` lies above the smoothing bound is a matter of the parameters. How often a key passes, and how
many challenges are admissible, is not stated. -/
noncomputable section
namespace Glaze
open MeasureTheory ProbabilityTheory Real
open scoped Matrix

/-- An element of `ℝ[X]/(X^256 + 1)`, by its coefficients. -/
abbrev Elt := Fin 256 → ℝ

/-- The roots `ζ_j = e^{πi(2j + 1)/256}` of `X^256 + 1`. -/
def root (j : Fin 256) : ℂ := Complex.exp (π * Complex.I * (2 * (j : ℕ) + 1) / 256)

/-- The value `x(ζ_j)`. -/
def value (x : Elt) (j : Fin 256) : ℂ := ∑ k, (x k : ℂ) * root j ^ (k : ℕ)

/-- The mean over the 256 roots. -/
def avg (g : Fin 256 → ℝ) : ℝ := (∑ j, g j) / 256

/-- The standard deviation over the 256 roots. -/
def sd (g : Fin 256 → ℝ) : ℝ := √(avg fun j => (g j - avg g) ^ 2)

/-- The matrix of multiplication by `a` modulo `X^256 + 1`. -/
def times (a : Elt) : Matrix (Fin 256) (Fin 256) ℝ := fun k e => if e ≤ k then a (k - e) else -a (k - e)

/-- `a = a*` for the conjugate `a*(X) = a(X⁻¹)`: coefficient `256 - m` is the negative of coefficient `m`. -/
def SelfAdjoint (a : Elt) : Prop := ∀ m : Fin 256, m ≠ 0 → a (-m) = -a m

/-- The challenge has squared length `τ`, and the root mean square of `|c(ζ)|² - τ` is at most `A`. -/
def Admissible (τ A : ℝ) (c : Elt) : Prop := ∑ k, c k ^ 2 = τ ∧ √(avg fun j => (‖value c j‖ ^ 2 - τ) ^ 2) ≤ A

/-- What the key check reads: a rest of `r` polynomials, its `κ`, and the public parameters of the row. -/
structure Checked (r : ℕ) where
  /-- The rest `x`. -/
  poly : Fin r → Elt
  /-- `κ`. -/
  kappa : Elt
  /-- The deviations `σ_p` of `Σ₀`. -/
  dev : Fin r → ℝ
  /-- `r₂`, with `Σ = Σ₀ + r₂² I`. -/
  round : ℝ
  /-- The reserve `ω²`. -/
  reserve : ℝ
  /-- The public length `B`. -/
  len : ℝ

namespace Checked
variable {r : ℕ} (R : Checked r)

/-- `Γ(ζ_j) = Σ_p |x_p(ζ_j)|²/σ_p²`. -/
def load (j : Fin 256) : ℝ := ∑ p, ‖value (R.poly p) j‖ ^ 2 / R.dev p ^ 2

/-- `κ(ζ_j)²`, read on the real part. -/
def kappaSq (j : Fin 256) : ℝ := (value R.kappa j).re ^ 2

/-- `Σ₀`. Place `i` is coefficient `i mod 256` of polynomial `i / 256`. -/
def cov₀ : Matrix (Fin (r * 256)) (Fin (r * 256)) ℝ := Matrix.diagonal fun i => R.dev i.divNat ^ 2

/-- `Σ = Σ₀ + r₂² I`. -/
def cov : Matrix (Fin (r * 256)) (Fin (r * 256)) ℝ := Matrix.diagonal fun i => R.dev i.divNat ^ 2 + R.round ^ 2

/-- `X`, the matrix of `c ↦ c x`. -/
def matrix : Matrix (Fin (r * 256)) (Fin 256) ℝ := fun i e => times (R.poly i.divNat) i.modNat e

/-- The party of the padded latent, for this rest and the challenge `c`. -/
def party (c : Elt) : Party (r * 256) 256 := ⟨R.cov, R.matrix, times R.kappa, WithLp.toLp 2 c, R.len⟩

/-- The parameters are in range: positive deviations, `0 ≤ ω² < 1` and `B ≥ 0`. -/
def InRange : Prop := (∀ p, 0 < R.dev p) ∧ 0 ≤ R.reserve ∧ R.reserve < 1 ∧ 0 ≤ R.len

/-- The rest passes the key check with its `κ`. -/
def Passes (τ A D₀ : ℝ) : Prop :=
  SelfAdjoint R.kappa ∧ (∀ j, (2 : ℝ)⁻¹ ^ 10 ≤ (value R.kappa j).re) ∧ (∀ j, R.load j / (1 - R.reserve) ≤ R.kappaSq j) ∧
  τ * avg R.kappaSq + A * sd R.kappaSq ≤ R.len ^ 2 ∧ τ * avg R.load + A * sd R.load ≤ R.len ^ 2 - D₀ ^ 2
end Checked

/-- **What the key check gives.** For a rest that passes and every admissible challenge `c`:
1. the premises `Party.Ok` of the padded latent hold, `‖κ c‖ ≤ B` among them;
2. `‖c x‖²_Σ ≤ B² - D₀²`;
3. `X κ⁻¹ (X κ⁻¹)ᵀ = X κ⁻² Xᵀ`, the form in which the protocol writes the covariance of the noise;
4. `Σ₀ - X κ⁻² Xᵀ ⪰ ω² Σ₀`, and so `Σ - X κ⁻² Xᵀ ⪰ ω² Σ₀`. -/
def KeyCheck : Prop := ∀ (r : ℕ) (R : Checked r) (τ A D₀ : ℝ) (c : Elt), R.InRange → R.Passes τ A D₀ → Admissible τ A c →
  (R.party c).Ok ∧ (R.party c).shiftSq ≤ R.len ^ 2 - D₀ ^ 2 ∧
  (R.party c).lift * (R.party c).liftᵀ = R.matrix * ((times R.kappa)⁻¹ * (times R.kappa)⁻¹) * R.matrixᵀ ∧
  (R.cov₀ - (R.party c).lift * (R.party c).liftᵀ - R.reserve • R.cov₀).PosSemidef ∧
  (R.cov - (R.party c).lift * (R.party c).liftᵀ - R.reserve • R.cov₀).PosSemidef

/-- **The dither, from the key check alone.** For a rest that passes with `D₀ > 0` and an admissible challenge, with a
standard normal latent and independent noise as in `LatentLaw`, the padded score less the true log-ratio has the
distribution of the comb's dither at some `D ≥ D₀`. -/
def CheckedDither : Prop := ∀ (r : ℕ) (R : Checked r) (τ A D₀ : ℝ) (c : Elt) (Ω : Type) [MeasurableSpace Ω]
  (pr : Measure Ω) [IsProbabilityMeasure pr] (g : Ω → Vec (256 + 1)) (n : Ω → Vec (r * 256)),
  R.InRange → R.Passes τ A D₀ → Admissible τ A c → 0 < D₀ → Measurable g → Measurable n → IndepFun g n pr →
  pr.map g = stdGaussian (Vec (256 + 1)) →
  pr.map n = multivariateGaussian 0 ((R.party c).cov - (R.party c).lift * (R.party c).liftᵀ) →
  ∃ D, D₀ ≤ D ∧
    pr.map (fun ω => (R.party c).padded (g ω) - (R.party c).trueScore ((R.party c).nonce (g ω) (n ω))) = dither D

end Glaze
