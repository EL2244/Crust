import LowerBounds.Leak.Statement
/-! # Gaussian preprocessing that two sessions share

Two sessions draw their nonces `y₁` and `y₂` from one piece of preprocessing, so the nonces are dependent. Session `j` has
the response `z_j = y_j + u_j`, where the shift `u_j = C_j s` is its challenge times the key, and shows it only if a test
of its own accepts. This file treats nonces over the reals. `Statement/Reuse` has the discrete form of the first claim.

* `Pair`: the accepted pair is the product of the two accepted responses, weighted by the ratio of the joint
  distribution of the nonces to the product of their marginals, at a point that the key shifts.
* `Shows`: for Gaussian nonces with cross-covariance `K`, and any tests whose accepted responses are free of the key, the
  pair tells apart two keys unless their difference `d` has `K C₂ d = 0` and `Kᵀ C₁ d = 0`.
* `Alone`, `Law`: under Gaussian rejection each response alone is a centred Gaussian, and the pair is a Gaussian with mean
  `(-K u₂, -Kᵀ u₁)`, apart from the tail where the tests clip.
* `LeastSquares`, `Count`, `CountScalar`, `Count65`: so accepted pairs are noisy linear equations in the key, and least
  squares recovers it. This estimator reads only the first responses, and with a correlation `χ` it needs at most
  `1 / χ²` times as many pairs as unrejected responses. An estimator on both responses needs fewer, about `(1 - χ²) / 2`
  times as many for unrelated challenges, so `1 / χ²` bounds the attack's cost from above and is no price.

The tests are Gaussian rejection alone and do not apply the verifier's bound `γ₁ - β` on `z`. At deviation 124,000 that
bound drops 3.0% of responses, so the counts do not cover output that FIPS 204's verifier accepts as it stands. Tests that
read the other session lie outside too: a second test that reads the first response can make the pair free of the key.

Lengths are in units of the nonce's deviation: each nonce has covariance 1, and the matrix `C_j` is multiplication by
the challenge, divided by that deviation. The challenges are fixed, and the nonces do not depend on them. -/
noncomputable section
namespace LowerBounds.Leak.Gauss
open Matrix MeasureTheory ProbabilityTheory Real
open scoped ENNReal

/-! ## Any nonces -/

section
variable {Y : Type} [AddCommGroup Y] [MeasurableSpace Y]

/-- A test accepts the nonce `y` with chance `a y`. It may read the key and the challenge, which are fixed here. -/
def IsTest (a : Y → ℝ≥0∞) : Prop := Measurable a ∧ ∀ y, a y ≤ 1

/-- The response `y + u` of one session, where the nonce `y` is drawn from `p`, kept with chance `a y`. The total mass is
the pass rate. -/
def once (p : Measure Y) (a : Y → ℝ≥0∞) (u : Y) : Measure Y := (p.withDensity a).map fun y => y + u

/-- The responses of both sessions, kept if both tests accept. The tests toss their own coins. -/
def twice (p : Measure (Y × Y)) (a₁ a₂ : Y → ℝ≥0∞) (u₁ u₂ : Y) : Measure (Y × Y) :=
  (p.withDensity fun y => a₁ y.1 * a₂ y.2).map fun y => (y.1 + u₁, y.2 + u₂)

end

/-- **The pair.** Let `Λ` be the density of the nonces' joint distribution against the product of its marginals. Then
`Λ (z₁ - u₁, z₂ - u₂)` is the density of the accepted pair against the product of the two accepted responses. -/
def Pair : Prop :=
  ∀ (Y : Type) [AddCommGroup Y] [MeasurableSpace Y] [MeasurableAdd Y] (p : Measure (Y × Y)) [IsProbabilityMeasure p]
    (Λ : Y × Y → ℝ≥0∞) (a₁ a₂ : Y → ℝ≥0∞) (u₁ u₂ : Y), Measurable Λ → IsTest a₁ → IsTest a₂ →
    p = (p.fst.prod p.snd).withDensity Λ →
    twice p a₁ a₂ u₁ u₂ = ((once p.fst a₁ u₁).prod (once p.snd a₂ u₂)).withDensity fun z => Λ (z.1 - u₁, z.2 - u₂)

/-! ## Gaussian nonces -/

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The matrix `K` has norm below 1. -/
def Contracts (K : Matrix ι ι ℝ) : Prop := ∀ x ≠ 0, (K *ᵥ x) ⬝ᵥ (K *ᵥ x) < x ⬝ᵥ x

/-- Two jointly Gaussian vectors with means `m₁` and `m₂`, each of covariance 1, with cross-covariance `K`. -/
def gaussPair (K : Matrix ι ι ℝ) (m₁ m₂ : ι → ℝ) : Measure ((ι → ℝ) × (ι → ℝ)) :=
  (multivariateGaussian (WithLp.toLp 2 (Sum.elim m₁ m₂)) (fromBlocks 1 K Kᵀ 1)).map
    fun y => (fun i => y (.inl i), fun i => y (.inr i))

/-- The nonces of the two sessions are centred. -/
def nonces (K : Matrix ι ι ℝ) : Measure ((ι → ℝ) × (ι → ℝ)) := gaussPair K 0 0

/-- **The pair shows the key.** The tests `a₁ k` and `a₂ k` under the key `k` are arbitrary. Let each accepted response
alone be the same under the keys `s` and `s'`, with a positive pass rate. If the accepted pairs agree too, up to a factor
`r`, then the correlation hides the difference of the keys: `K C₂ (s - s') = 0` and `Kᵀ C₁ (s - s') = 0`. The factor `r`
lets the chance that both tests accept differ under the two keys, so equal distributions given that both tests accept are enough. The claim
shows that the distributions differ and gives no count, so it rules out no design that spends a budget of leakage. -/
def Shows : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (K : Matrix ι ι ℝ) (C₁ C₂ : Matrix ι κ ℝ)
    (a₁ a₂ : (κ → ℝ) → (ι → ℝ) → ℝ≥0∞) (s s' : κ → ℝ) (r : ℝ≥0∞),
    let first k := once (nonces K).fst (a₁ k) (C₁ *ᵥ k)
    let second k := once (nonces K).snd (a₂ k) (C₂ *ᵥ k)
    let both k := twice (nonces K) (a₁ k) (a₂ k) (C₁ *ᵥ k) (C₂ *ᵥ k)
    Contracts K → (∀ k, IsTest (a₁ k)) → (∀ k, IsTest (a₂ k)) →
    first s = first s' → second s = second s' → first s ≠ 0 → second s ≠ 0 → both s = r • both s' →
    K *ᵥ C₂ *ᵥ (s - s') = 0 ∧ Kᵀ *ᵥ C₁ *ᵥ (s - s') = 0

/-! ## Gaussian rejection -/

/-- The Gaussian weight `exp (-‖x‖² / 2)`. -/
def rho (x : ι → ℝ) : ℝ := exp (-(x ⬝ᵥ x) / 2)

/-- Gaussian rejection with constant `M` for the shift `u`: the response `z = y + u` is kept with chance
`min (1, rho z / (M rho (z - u)))`. -/
def gaussTest (M : ℝ) (u y : ι → ℝ) : ℝ≥0∞ := min 1 (ENNReal.ofReal (rho (y + u) / (M * rho y)))

/-- The responses at which the test does not clip its chance to 1. -/
def unclipped (M : ℝ) (u : ι → ℝ) : Set (ι → ℝ) := {z | rho z ≤ M * rho (z - u)}

/-- **Each response alone.** Where the test does not clip, an accepted response has the distribution of the nonce itself,
with mass `1 / M`. The test has removed its own session's shift. -/
def Alone : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (u : ι → ℝ) (M : ℝ), Contracts K → 0 < M →
    ∀ p, p = (nonces K).fst ∨ p = (nonces K).snd →
      (once p (gaussTest M u) u).restrict (unclipped M u) = (ENNReal.ofReal (1 / M) • p).restrict (unclipped M u)

/-- **The pair under Gaussian rejection.** Where neither test clips, the accepted pair is a multiple of the Gaussian pair
with means `-K u₂` and `-Kᵀ u₁`. Elsewhere it lies below that multiple. Each test leaves the other session's shift,
scaled by the correlation. -/
def Law : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (u₁ u₂ : ι → ℝ) (M₁ M₂ : ℝ),
    let both := twice (nonces K) (gaussTest M₁ u₁) (gaussTest M₂ u₂) u₁ u₂
    let ideal := ENNReal.ofReal (exp (u₁ ⬝ᵥ K *ᵥ u₂) / (M₁ * M₂)) • gaussPair K (-(K *ᵥ u₂)) (-(Kᵀ *ᵥ u₁))
    let R := unclipped M₁ u₁ ×ˢ unclipped M₂ u₂
    Contracts K → 0 < M₁ → 0 < M₂ → both.restrict R = ideal.restrict R ∧ both ≤ ideal

/-! ## The count -/

/-- The sum `G` of the matrices `D_jᵀ D_j`. -/
def gram {Q : ℕ} (D : Fin Q → Matrix ι κ ℝ) : Matrix κ κ ℝ := ∑ j, (D j)ᵀ * D j

/-- The least-squares estimate of `s` from vectors `x_j` near `D_j s`, rounded in each coefficient. -/
def estimate {Q : ℕ} (D : Fin Q → Matrix ι κ ℝ) (x : Fin Q → ι → ℝ) : κ → ℤ :=
  fun i => round (((gram D)⁻¹ *ᵥ ∑ j, (D j)ᵀ *ᵥ x j) i)

/-- **Least squares.** Let the attacker see `y_j + D_j s` for an integer key `s` of any size, with independent noise `y_j`
that is centred and sub-Gaussian of width `σ`. If `G` is invertible and the diagonal of its inverse is at most `v`, the
estimate is the key but for the chance on the right. For `Q` uniform challenges of weight `τ` the diagonal tends to
`1 / (τ Q)`, which is not proved here. -/
def LeastSquares : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (Q : ℕ) (D : Fin Q → Matrix ι κ ℝ)
    (ν : Fin Q → Measure (ι → ℝ)) [∀ j, IsProbabilityMeasure (ν j)] (s : κ → ℤ) (σ v : ℝ),
    0 < σ → 0 < v → (gram D).det ≠ 0 → (∀ i, (gram D)⁻¹ i i ≤ v) →
    (∀ j θ, ∫⁻ y, ENNReal.ofReal (exp (θ ⬝ᵥ y)) ∂ν j ≤ ENNReal.ofReal (exp (σ ^ 2 * (θ ⬝ᵥ θ) / 2))) →
    Measure.pi ν {y | estimate D (fun j => y j + D j *ᵥ fun i => (s i : ℝ)) ≠ s} ≤
      ENNReal.ofReal (2 * Fintype.card κ * exp (-1 / (8 * σ ^ 2 * v)))

/-- A bound on the chance that one of two tests with constant `M` clips, for shifts of length at most `β`. -/
def tail (M β : ℝ) : ℝ := 2 * exp (-(log M - 3 * β ^ 2 / 2) ^ 2 / (2 * β ^ 2))

/-- `Q` independent uses of shared preprocessing, each by two sessions with challenges `C₁ j` and `C₂ j` under Gaussian
rejection with constant `M`, given that all tests accept. -/
def accepted {Q : ℕ} (K : Matrix ι ι ℝ) (M : ℝ) (C₁ C₂ : Fin Q → Matrix ι κ ℝ) (s : κ → ℝ) :
    Measure (Fin Q → (ι → ℝ) × (ι → ℝ)) :=
  Measure.pi fun j =>
    (twice (nonces K) (gaussTest M (C₁ j *ᵥ s)) (gaussTest M (C₂ j *ᵥ s)) (C₁ j *ᵥ s) (C₂ j *ᵥ s))[|Set.univ]

/-- The shifts have length at most `β`, and `M` is large enough that the tests seldom clip. -/
def Seldom {Q : ℕ} (M β : ℝ) (C₁ C₂ : Fin Q → Matrix ι κ ℝ) (s : κ → ℝ) : Prop :=
  0 < M ∧ 0 < β ∧ 3 * β ^ 2 / 2 ≤ log M ∧ tail M β < 1 ∧
    ∀ j, (C₁ j *ᵥ s) ⬝ᵥ (C₁ j *ᵥ s) ≤ β ^ 2 ∧ (C₂ j *ᵥ s) ⬝ᵥ (C₂ j *ᵥ s) ≤ β ^ 2

/-- **The count.** From the first responses of `Q` accepted pairs and the second challenges, least squares with the
matrices `-K C₂` recovers the key as from unrejected responses with noise of width 1, up to a factor for the tail. -/
def Count : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (Q : ℕ) (K : Matrix ι ι ℝ)
    (C₁ C₂ : Fin Q → Matrix ι κ ℝ) (s : κ → ℤ) (M β v : ℝ),
    let D j := -(K * C₂ j)
    Contracts K → Seldom M β C₁ C₂ (fun i => s i) → 0 < v → (gram D).det ≠ 0 → (∀ i, (gram D)⁻¹ i i ≤ v) →
    accepted K M C₁ C₂ (fun i => s i) {z | estimate D (fun j => (z j).1) ≠ s} ≤
      ENNReal.ofReal (2 * Fintype.card κ * exp (-1 / (8 * v)) / (1 - tail M β) ^ Q)

/-- **For a correlation `χ` this estimator needs at most `1 / χ²` times as many pairs.** If `K` is `χ` times the identity and `v` bounds the diagonal of `G⁻¹` for the second
challenges themselves, the exponent is `χ²` times that of `LeastSquares` at width 1. -/
def CountScalar : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (Q : ℕ) (χ : ℝ)
    (C₁ C₂ : Fin Q → Matrix ι κ ℝ) (s : κ → ℤ) (M β v : ℝ),
    χ ≠ 0 → |χ| < 1 → Seldom M β C₁ C₂ (fun i => s i) → 0 < v → (gram C₂).det ≠ 0 → (∀ i, (gram C₂)⁻¹ i i ≤ v) →
    accepted (χ • 1) M C₁ C₂ (fun i => s i) {z | estimate C₂ (fun j => -χ⁻¹ • (z j).1) ≠ s} ≤
      ENNReal.ofReal (2 * Fintype.card κ * exp (-χ ^ 2 / (8 * v)) / (1 - tail M β) ^ Q)

/-! ## At the sizes of ML-DSA-65 -/

/-- Multiplication by the challenge `c` on five ring elements, in units of the deviation 124,000. -/
def mulBy (c : Poly) : Matrix (Fin (5 * 256)) (Fin (5 * 256)) ℝ :=
  fun i k => (Common.scale c (Pi.single k 1 : Common.Vec 5 ℤ) i : ℤ) / 124000

/-- **The count for `s₁`.** Nonces of deviation 124,000 with correlation `χ`, challenges of weight 49 and Gaussian
rejection with `M = 3`. If the diagonal of `G⁻¹` is within 1% of `124000² / (49 Q)`, the value that uniform challenges
approach, then `2^35 / χ²` accepted pairs give `s₁`, but for a chance of 1/128. The deviation is that of each coefficient
of a nonce over the reals. As `Q ≤ 2^64`, the claim speaks only of `χ² ≥ 2^-29`. The tests do not apply the verifier's
bound on `z`. -/
def Count65 : Prop :=
  ∀ (Q : ℕ) (χ : ℝ) (c₁ c₂ : Fin Q → Poly) (s : Common.Vec 5 ℤ),
    let C₁ j := mulBy (c₁ j)
    let C₂ j := mulBy (c₂ j)
    χ ≠ 0 → |χ| < 1 → 2 ^ 35 ≤ χ ^ 2 * Q → Q ≤ 2 ^ 64 → (∀ j, c₁ j ∈ Ball 49 ∧ c₂ j ∈ Ball 49) → Common.size s ≤ 4 →
    (gram C₂).det ≠ 0 → (∀ i, (gram C₂)⁻¹ i i ≤ 1.01 * 124000 ^ 2 / (49 * Q)) →
    accepted (χ • 1) 3 C₁ C₂ (fun i => s i) {z | estimate C₂ (fun j => -χ⁻¹ • (z j).1) ≠ s} ≤ 1 / 128

end LowerBounds.Leak.Gauss
