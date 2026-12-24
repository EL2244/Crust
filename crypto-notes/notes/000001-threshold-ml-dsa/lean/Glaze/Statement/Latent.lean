import Glaze.Statement.Comb

/-! # Glaze, lemma 2: the padded latent

An honest party does not draw its nonce directly. It draws a *latent* vector `g = (g₀, g')` of `m + 1` standard normal
values (`m = 256`, one per coefficient of a challenge), and then the nonce `y° = X κ⁻¹ g₀ + n`, where `X` is the matrix of
`c ↦ c x` for its rest `x`, `κ = κ*` is a self-adjoint ring element that it proves in range, and `n` is independent normal
noise that fills the covariance up to `Σ`. Its *padded score* is `θ̂ = -⟨k, g⟩ - B²/2` with `k = (κc, ς)`, where the pad
`ς = √(B² - ‖κc‖²)` makes `‖k‖ = B` for a public `B`. The true log-ratio of Gaussian rejection for the response
`y° + c x` is `θ = -⟨y°, c x⟩_Σ - ‖c x‖²_Σ/2`, with `⟨u, v⟩_Σ = uᵀ Σ⁻¹ v`.

The lemma: `y° ~ N(0, Σ)`; `θ̂ ~ N(-B²/2, B²)`, one law for every key; and `θ̂ - θ` is independent of `y°`, normal with
mean `-D²/2` and variance `D² = B² - ‖c x‖²_Σ`. So a pass with weight `e^{θ̂}` is a pass with weight `e^{θ}` times an
independent factor. The proof is the covariance identity `Cov(θ̂, y°) = -X κ⁻¹ κ c = -X c = Cov(θ, y°)`.

The latent itself is forced by a coin: the party commits to a direction, a joint coin rotates it, and the radius is
drawn from the chi law. `LatentForced` says that then `g` is standard normal and independent of the coin, and `Polar`
that a uniform direction times an independent chi radius is standard normal.

**Model.** Real arithmetic with exact normal draws. The ring is abstracted: `X` and `κ` are any matrices, `κ`
invertible (self-adjointness is not needed), and `Σ` any positive definite covariance with `Σ ⪰ X κ⁻¹ (X κ⁻¹)ᵀ`. `proofs/glaze.md` cuts the radius at the
`2^{-78}` and `1 - 2^{-78}` quantiles and draws it within one of 63 intervals named by two shifted indices; here the radius has the whole chi
law, which is what intervals named with their own chances, 1/32 or 1/1024, give before the cut. The smoothing of the
commitment, part (d) of Lemma 2 there, is Rime's and is not restated. -/
noncomputable section
namespace Glaze
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace Matrix

/-- `ℝ^n` with the Euclidean norm. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- What one honest party's nonce and score are built from, for one challenge. -/
structure Party (d m : ℕ) where
  /-- `Σ`, the covariance of the party's nonce. -/
  cov : Matrix (Fin d) (Fin d) ℝ
  /-- `X`, the matrix of `c ↦ c x` for the party's rest `x`. -/
  rest : Matrix (Fin d) (Fin m) ℝ
  /-- `κ`, as the matrix of multiplication by it. -/
  kappa : Matrix (Fin m) (Fin m) ℝ
  /-- The challenge `c`. -/
  chal : Vec m
  /-- The public length `B`. -/
  len : ℝ

namespace Party
variable {d m : ℕ} (P : Party d m)

/-- `X κ⁻¹`, which carries the latent into the nonce. -/
def lift : Matrix (Fin d) (Fin m) ℝ := P.rest * P.kappa⁻¹

/-- `κ c`. -/
def kc : Vec m := Matrix.toEuclideanLin P.kappa P.chal

/-- The pad `ς = √(B² - ‖κ c‖²)`. -/
def pad : ℝ := √(P.len ^ 2 - ‖P.kc‖ ^ 2)

/-- `k = (κ c, ς)`, of length `B`. -/
def key : Vec (m + 1) := WithLp.toLp 2 (Fin.snoc (WithLp.ofLp P.kc) P.pad)

/-- `c x`, the shift of the response. -/
def shift : Vec d := Matrix.toEuclideanLin P.rest P.chal

/-- `‖c x‖²_Σ = (c x)ᵀ Σ⁻¹ (c x)`. -/
def shiftSq : ℝ := ⟪P.shift, Matrix.toEuclideanLin P.cov⁻¹ P.shift⟫

/-- `D² = B² - ‖c x‖²_Σ`, the variance of `θ̂ - θ`. -/
def gap : ℝ := P.len ^ 2 - P.shiftSq

/-- The first `m` coordinates `g₀` of the latent `g = (g₀, g')`. -/
def head (g : Vec (m + 1)) : Vec m := WithLp.toLp 2 fun i => g (Fin.castSucc i)

/-- The nonce `y° = X κ⁻¹ g₀ + n`. -/
def nonce (g : Vec (m + 1)) (n : Vec d) : Vec d := Matrix.toEuclideanLin P.lift (head g) + n

/-- The padded score `θ̂ = -⟨k, g⟩ - B²/2`. -/
def padded (g : Vec (m + 1)) : ℝ := -⟪P.key, g⟫ - P.len ^ 2 / 2

/-- The true log-ratio `θ = -⟨y, c x⟩_Σ - ‖c x‖²_Σ/2` of Gaussian rejection at the nonce `y`. -/
def trueScore (y : Vec d) : ℝ := -⟪y, Matrix.toEuclideanLin P.cov⁻¹ P.shift⟫ - P.shiftSq / 2

/-- The premises: `Σ` is positive definite, `κ` invertible, `‖κ c‖ ≤ B` (the key check), and the noise's covariance
`Σ - X κ⁻¹ (X κ⁻¹)ᵀ` is positive semidefinite. -/
def Ok : Prop :=
  P.cov.PosDef ∧ IsUnit P.kappa.det ∧ ‖P.kc‖ ≤ P.len ∧ (P.cov - P.lift * P.liftᵀ).PosSemidef

end Party

/-- **Lemma 2 (the padded latent), parts (b) and (c).** Let the latent `g` be standard normal and the noise `n` normal
with mean zero and covariance `Σ - X κ⁻¹ (X κ⁻¹)ᵀ`, independent of `g`. Then the nonce `y°` is `N(0, Σ)`, the padded
score `θ̂` is `N(-B²/2, B²)`, and `θ̂ - θ` is independent of `y°` and `N(-D²/2, D²)`. -/
def LatentLaw : Prop := ∀ (d m : ℕ) (P : Party d m) (Ω : Type) [MeasurableSpace Ω] (pr : Measure Ω)
  [IsProbabilityMeasure pr] (g : Ω → Vec (m + 1)) (n : Ω → Vec d),
  P.Ok → Measurable g → Measurable n → IndepFun g n pr →
  pr.map g = stdGaussian (Vec (m + 1)) → pr.map n = multivariateGaussian 0 (P.cov - P.lift * P.liftᵀ) →
  pr.map (fun ω => P.nonce (g ω) (n ω)) = multivariateGaussian 0 P.cov ∧
  pr.map (fun ω => P.padded (g ω)) = gaussianReal (-P.len ^ 2 / 2) (P.len ^ 2).toNNReal ∧
  IndepFun (fun ω => P.padded (g ω) - P.trueScore (P.nonce (g ω) (n ω))) (fun ω => P.nonce (g ω) (n ω)) pr ∧
  pr.map (fun ω => P.padded (g ω) - P.trueScore (P.nonce (g ω) (n ω))) = gaussianReal (-P.gap / 2) P.gap.toNNReal

/-- **The difference is the comb's dither.** Let the key check give `‖c x‖²_Σ ≤ B² - D₀²` with `D₀ > 0`. (`proofs/glaze.md` derives this bound from its spectral
key check by the Cauchy-Schwarz inequality, for every admissible challenge; that
step is a premise here, and `KeyCheck` in `Statement/KeyCheck` proves it.) Then, under the premises of `LatentLaw`, the law of `θ̂ - θ` is the comb's dither `dither D` for
some `D ≥ D₀`, so `D ≠ 0` as `Comb` asks. -/
def DitherLink : Prop := ∀ (d m : ℕ) (P : Party d m) (D0 : ℝ) (Ω : Type) [MeasurableSpace Ω] (pr : Measure Ω)
  [IsProbabilityMeasure pr] (g : Ω → Vec (m + 1)) (n : Ω → Vec d),
  P.Ok → 0 < D0 → P.shiftSq ≤ P.len ^ 2 - D0 ^ 2 → Measurable g → Measurable n → IndepFun g n pr →
  pr.map g = stdGaussian (Vec (m + 1)) → pr.map n = multivariateGaussian 0 (P.cov - P.lift * P.liftᵀ) →
  ∃ D, D0 ≤ D ∧ pr.map (fun ω => P.padded (g ω) - P.trueScore (P.nonce (g ω) (n ω))) = dither D

/-! ## Radius and direction -/

/-- The uniform law on the unit sphere of `ℝ^n`: the surface measure of the sphere, scaled to total one, as a law on
`ℝ^n`. -/
def sphereLaw (n : ℕ) : Measure (Vec n) :=
  ((volume : Measure (Vec n)).toSphere Set.univ)⁻¹ • (volume : Measure (Vec n)).toSphere.map Subtype.val

/-- The unnormalized density `r^{n-1} e^{-r²/2}` of the chi law with `n` degrees of freedom. -/
def chiDensity (n : ℕ) (r : ℝ) : ℝ := r ^ (n - 1) * exp (-r ^ 2 / 2)

/-- The chi law with `n` degrees of freedom: on `(0, ∞)`, with density proportional to `r^{n-1} e^{-r²/2}`. -/
def chiLaw (n : ℕ) : Measure ℝ :=
  (∫⁻ r in Set.Ioi 0, ENNReal.ofReal (chiDensity n r))⁻¹ •
    (volume.restrict (Set.Ioi 0)).withDensity fun r => ENNReal.ofReal (chiDensity n r)

/-- **A uniform direction with an independent chi radius is standard normal.** -/
def Polar : Prop := ∀ n : ℕ, 0 < n →
  ((chiLaw n).prod (sphereLaw n)).map (fun p => p.1 • p.2) = stdGaussian (Vec n)

/-- **The uniform law on the sphere is unchanged by every rotation and reflection.** -/
def SphereInvariant : Prop := ∀ (n : ℕ) (L : Vec n ≃ₗᵢ[ℝ] Vec n), (sphereLaw n).map L = sphereLaw n

/-- **Lemma 2, part (a).** An honest party's latent `g = ρ O â`, from a hidden uniform direction `â`, a coin's rotation
`O` and an independent chi radius `ρ`, is standard normal and independent of the coin, whatever the law of the coin. -/
def LatentForced : Prop := ∀ (n : ℕ) (T : Type) [MeasurableSpace T] (τ : Measure T) [IsProbabilityMeasure τ]
  (rot : T → (Vec n ≃ₗᵢ[ℝ] Vec n)), 0 < n → Measurable (fun p : T × Vec n => rot p.1 p.2) →
  (τ.prod ((chiLaw n).prod (sphereLaw n))).map (fun p => (p.1, p.2.1 • rot p.1 p.2.2)) =
    τ.prod (stdGaussian (Vec n))

end Glaze
