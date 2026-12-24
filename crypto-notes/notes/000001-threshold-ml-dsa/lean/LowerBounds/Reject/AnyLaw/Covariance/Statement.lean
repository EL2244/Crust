import LowerBounds.Reject.AnyLaw.Statement
/-! # Local nonces of any density, under a bound on covariances

The model is that of `LowerBounds.Reject.AnyLaw`, on real vectors with Lebesgue measure. Key parts are Gaussian, with
independent coefficients. Pieces have any densities, and their coefficients need not be independent. Only their
covariances are bounded: given any data, they sum to at most the covariance of a nonce at the reference widths.

* `OnePiece`: the mass of a piece's envelope is at most the mean of an explicit function `F` of a random length `A`,
  whose mean square the covariance bounds, plus a rest. To first order `F A` is `exp(-L b / A)`, where `b` is the length
  of the shift in deviations of the piece and `L` is about `K`. The rest is small only if the shift is spread over many
  polynomials: near `K = 8` and `k₂ = 19` its last term is negligible on both blocks and above 1 on one polynomial of 256
  coefficients. From a rest of 1 on
  the claim says nothing. `TwoBlocks` is the case of ML-DSA-65's two blocks, and says nothing at `h = 0`.
* `AttemptsPlain`, `AttemptsFree` and `AttemptsChecked`: with an opened commitment, at the reference widths and for hard
  key parts, a pass takes at least 61, 1,280 and 44,000 attempts at 9, 13 and 17 parties if the parties only send
  messages. The same counts hold for any test on free inputs, if the split of the variance is fixed ahead. Any test on
  checked inputs takes at least 3.9, 7.5 and 12.

The counts are for one attempt on fresh states with one challenge, and for a statistical key-free proof for each party
against all the others. Its error is `2^-64` for each pass, in squared Hellinger distance with no factor 1/2. A
statistical distance of `2^-64` counts as an error of `2^-63`, where no count is proved here and the method gives a little
less. The counts lie at or under those for Gaussian pieces, which are proved apart and are no special case of these.

The reason: at each response, weigh the key parts in a half-space that points against the response. The chance that a
true response meets its own key part there is a Gaussian tail, which reads the piece only through one length.

**The widths are a premise.** The model has no verifier. `Narrow` binds the pieces as they are drawn, under all data, and
no last check supplies it. It leaves out the uniform nonce of FIPS 204, wider Gaussians, a public coin that mixes wide and
narrow nonces and rare wide private branches that lift the variance over the reference. The counts fall fast with the
widths: at widths 10% wider the method gives about 42, 660 and 16,800 (computed in `code/calc/variants/any_law_wider.py`, and not proved). With the verifier's
checks in place of the widths, far smaller counts are known (Theorem 6 of `proofs/lower-bounds/any-law.md`, on its premise (V)). `FixedSplit` takes the place of
`Narrow` on free inputs. It bounds each party's traces under every challenge, which pieces with fixed but correlated
coefficients can fail.

**What lies outside.** The limits of `LowerBounds.Reject.AnyLaw` hold here too. The hardness of key parts is an estimate and a
heuristic, and the counts fall fast for narrower ones. Key parts are real Gaussians with one deviation on each block.
Pieces on the integers have no density here, and no count is proved for them. The shift is the challenge times the key
part, for one challenge that the data hold. So offsets that read the public key, public picks that fix coefficients of
the challenge, staged openings, rounding to a grid and a centred row are outside. `LowerBounds.Reject.AnyLaw.Many` treats many
challenges for plain tests. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Covariance
open MeasureTheory ProbabilityTheory Real
open LowerBounds.Reject.Gauss (Vec width65 Hard)
open scoped ENNReal NNReal

variable {R n T : ℕ} {D : Type} [MeasurableSpace D]

/-- The chance that a standard normal exceeds `t`. -/
def tail (t : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Ioi t)

/-- The mean of a standard normal, given that it exceeds `K`. -/
def depth (K : ℝ) : ℝ := gaussianPDFReal 0 1 K / tail K

/-- The challenge times a key part, polynomial by polynomial. -/
def mul (C : Matrix (Fin n) (Fin n) ℝ) (u : Vec R n) : Vec R n := fun rk => ∑ k, C rk.2 k * u (rk.1, k)

/-- A key part: independent centred Gaussian coefficients, of deviation `ρ r` on polynomial `r`. -/
def keyDist (n : ℕ) (ρ : Fin R → ℝ) : Measure (Vec R n) := Measure.pi fun rk => gaussianReal 0 (ρ rk.1 ^ 2).toNNReal

/-- The challenge's squared entries sum to `n τ`, and it stretches no vector by more than `τ`. -/
def ChallengeOk (τ : ℝ) (C : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∑ a, ∑ b, C a b ^ 2 = n * τ ∧ ∀ v : Fin n → ℝ, ∑ b, (∑ a, C a b * v a) ^ 2 ≤ τ ^ 2 * ∑ a, v a ^ 2

/-- The trace of `C Cᵀ M` over polynomial `r`, where `M` is the covariance matrix of a piece with distribution `μ`. It is
infinite if one of the variances is. -/
def trace (C : Matrix (Fin n) (Fin n) ℝ) (μ : Measure (Vec R n)) (r : Fin R) : ℝ≥0∞ :=
  ∑ b, evariance (fun y => ∑ a, C a b * y (r, a)) μ

/-- The function `F` of the length `A`. With `l = depth K / (A + k₁ h)` it is
`exp(l h + (K l h)² / 8) ∏_r (1 + 2 l τ Ω_r / n)^(-n / 2 τ)`. -/
def fall (n τ K k₁ h : ℝ) (Ω : Fin R → ℝ) (A : ℝ) : ℝ :=
  let l := depth K / (A + k₁ * h)
  exp (l * h + (K * l * h) ^ 2 / 8) * ∏ r, (1 + 2 * l * τ * Ω r / n) ^ (-(n / (2 * τ)))

/-- The rest, where `s` is the sum of the `Ω_r`. -/
def rest (K k₁ k₂ ν h s : ℝ) : ℝ :=
  tail k₁ + tail (k₂ - K) / tail K + exp ((K * ν) ^ 2 / 8) * (1 + 2 * ν) ^ (1 / 2 - s / (2 * h))

/-- The number `m` is at most the mean of `min 1 (F A)` plus `e`, for some random `A ≥ a` with `E A² ≤ 1 + a²`. -/
def Under (m : ℝ≥0∞) (F : ℝ → ℝ) (e a : ℝ) : Prop :=
  ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ (∀ᵐ A ∂ν, a ≤ A) ∧ ∫⁻ A, ENNReal.ofReal (A ^ 2) ∂ν ≤ ENNReal.ofReal (1 + a ^ 2) ∧
    m ≤ ∫⁻ A, ENNReal.ofReal (min 1 (F A)) ∂ν + ENNReal.ofReal e

/-- **One piece.** Take a piece of density `f`, a key part of deviations `ρ r`, a cut `K > 0` with `δ = tail K`, and numbers
`k₁ > 0`, `k₂ > K` and `ν ≥ depth K / (k₂ - K)`. Give polynomial `r` a number `Ω_r ≥ 0` with `∑ Ω_r² / B_r ≤ 1`, where
`B_r = (n τ ρ_r)² / trace_r` is the squared shift on it in deviations of the piece, and let `h ≥ τ Ω_r / n` for all `r`. The
mass of the envelope is then at most `E min(1, F A)` plus the rest, for some `A ≥ k₂ h` with `E A² ≤ 1 + (k₂ h)²`. -/
def OnePiece : Prop :=
  ∀ (R n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (f : Vec R n → ℝ≥0) (ρ Ω : Fin R → ℝ) (τ K k₁ k₂ ν h : ℝ),
    0 < n → 0 < τ → ChallengeOk τ C → Measurable f → ∫⁻ y, f y = 1 → (∀ r, 0 < ρ r) → 0 < K → 0 < k₁ → K < k₂ →
    depth K / (k₂ - K) ≤ ν → (∀ r, 0 ≤ Ω r) →
    ∑ r, ENNReal.ofReal ((Ω r / (n * τ * ρ r)) ^ 2) * trace C (volume.withDensity fun y => f y) r ≤ 1 →
    0 < h → (∀ r, τ * Ω r / n ≤ h) →
    Under (∫⁻ z, envelope (keyDist n ρ) (tail K) fun u => f (z - mul C u)) (fall n τ K k₁ h Ω)
      (rest K k₁ k₂ ν h (∑ r, Ω r)) (k₂ * h)

/-- A value for each of the eleven polynomials: `a` on the five for `s₁` and `b` on the six for `s₂`. -/
def blocks (a b : ℝ) (r : Fin 11) : ℝ := if r.val < 5 then a else b

/-- The traces over the two blocks are at most `α₁` and `α₂` times those of a nonce of widths `σ₁` and `σ₂`. -/
def Shares (C : Matrix (Fin 256) (Fin 256) ℝ) (μ : Measure (Vec 11 256)) (σ₁ σ₂ α₁ α₂ : ℝ) : Prop :=
  ∑ r with r.val < 5, trace C μ r ≤ ENNReal.ofReal (α₁ * (1280 * 49 * σ₁ ^ 2)) ∧
    ∑ r with 5 ≤ r.val, trace C μ r ≤ ENNReal.ofReal (α₂ * (1536 * 49 * σ₂ ^ 2))

/-- **One piece, in ML-DSA-65's two blocks** of 1,280 and 1,536 coefficients, with `B_b = n_b τ ρ_b² / (α_b σ_b²)`,
`Ω₁² / B₁ + Ω₂² / B₂ ≤ 1` and `h = τ max(Ω₁ / 1280, Ω₂ / 1536)`. -/
def TwoBlocks : Prop :=
  ∀ (C : Matrix (Fin 256) (Fin 256) ℝ) (f : Vec 11 256 → ℝ≥0) (ρ₁ ρ₂ σ₁ σ₂ α₁ α₂ Ω₁ Ω₂ K k₁ k₂ ν h : ℝ),
    ChallengeOk 49 C → Measurable f → ∫⁻ y, f y = 1 → 0 < ρ₁ → 0 < ρ₂ → 0 < σ₁ → 0 < σ₂ → 0 < α₁ → 0 < α₂ →
    Shares C (volume.withDensity fun y => f y) σ₁ σ₂ α₁ α₂ → 0 < K → 0 < k₁ → K < k₂ → depth K / (k₂ - K) ≤ ν →
    0 ≤ Ω₁ → 0 ≤ Ω₂ →
    Ω₁ ^ 2 / (1280 * 49 * ρ₁ ^ 2 / (α₁ * σ₁ ^ 2)) + Ω₂ ^ 2 / (1536 * 49 * ρ₂ ^ 2 / (α₂ * σ₂ ^ 2)) ≤ 1 →
    h = 49 * max (Ω₁ / 1280) (Ω₂ / 1536) →
    Under (∫⁻ z, envelope (keyDist 256 (blocks ρ₁ ρ₂)) (tail K) fun u => f (z - mul C u))
      (fun A => let l := depth K / (A + k₁ * h)
        exp (l * h + (K * l * h) ^ 2 / 8) * ((1 + 2 * l * 49 * Ω₁ / 1280) ^ (-(1280 / (2 * 49) : ℝ)) *
          (1 + 2 * l * 49 * Ω₂ / 1536) ^ (-(1536 / (2 * 49) : ℝ))))
      (rest K k₁ k₂ ν h (Ω₁ + Ω₂)) (k₂ * h)

/-- ML-DSA-65's setting with an opened commitment: eleven polynomials of 256 real coefficients with Lebesgue measure, the
challenge `C d` of weight 49 under the data `d`, and key parts whose two deviations form a hard pair. -/
def Mldsa65 (P : Parties T D (Vec 11 256) (Vec 11 256)) (C : D → Matrix (Fin 256) (Fin 256) ℝ) : Prop :=
  P.vol = volume ∧ (∀ d, ChallengeOk 49 (C d) ∧ P.shift d = mul (C d)) ∧
    ∀ j, ∃ ρ₁ ρ₂, 0 < ρ₁ ∧ 0 < ρ₂ ∧ Hard ρ₂ ρ₁ ∧ P.key j = keyDist 256 (blocks ρ₁ ρ₂)

/-- *Covariances under the reference.* Under all data, the covariance matrices of the pieces sum to at most the diagonal
matrix of the squared reference widths, 124,000 and 24,500: in each direction `a` the variances sum to at most the
nonce's. -/
def Narrow (P : Parties T D (Vec 11 256) (Vec 11 256)) : Prop :=
  ∀ d (a : Vec 11 256), ∑ j, evariance (fun y => ∑ rk, a rk * y rk) (P.pieceDist j d) ≤
    ENNReal.ofReal (∑ rk, (width65 rk.1 * a rk) ^ 2)

/-- *A split that is fixed ahead.* Fractions that read no data and sum to at most 1 on each block bound the parties' traces
under all data. -/
def FixedSplit (P : Parties T D (Vec 11 256) (Vec 11 256)) (C : D → Matrix (Fin 256) (Fin 256) ℝ) : Prop :=
  ∃ α₁ α₂ : Fin T → ℝ, (∀ j, 0 ≤ α₁ j ∧ 0 ≤ α₂ j) ∧ ∑ j, α₁ j ≤ 1 ∧ ∑ j, α₂ j ≤ 1 ∧
    ∀ j d, Shares (C d) (P.pieceDist j d) 124000 24500 (α₁ j) (α₂ j)

/-- **Plain tests.** With a key-free proof of error `2^-64`, a plain protocol passes with chance at most 1/61 at 9 parties,
1/1,280 at 13 and 1/44,000 at 17, with or without a last check. -/
def AttemptsPlain : Prop :=
  ∀ (T N : ℕ) (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω] [Countable Msg]
    (P : Plain T D (Vec 11 256) (Vec 11 256) Ω Msg) (C : D → Matrix (Fin 256) (Fin 256) ℝ),
    (T, N) ∈ [(9, 61), (13, 1280), (17, 44000)] → P.Ok → Mldsa65 P.toParties C → Narrow P.toParties →
    P.KeyFree (1 / 2 ^ 64) → P.pass ≤ 1 / N

/-- **Free inputs.** The same counts hold for any test, if the split of the variance is fixed ahead. `Narrow` is then not
needed. -/
def AttemptsFree : Prop :=
  ∀ (T N : ℕ) (D : Type) [MeasurableSpace D] (M : Test T D (Vec 11 256) (Vec 11 256))
    (C : D → Matrix (Fin 256) (Fin 256) ℝ),
    (T, N) ∈ [(9, 61), (13, 1280), (17, 44000)] → M.Ok → Mldsa65 M.toParties C → FixedSplit M.toParties C →
    M.KeyFree (1 / 2 ^ 64) → M.passHonest ≤ 1 / N

/-- **Checked inputs.** Any test passes with chance at most 1/3.9 at 9 parties, 1/7.5 at 13 and 1/12 at 17. -/
def AttemptsChecked : Prop :=
  ∀ (T N : ℕ) (D : Type) [MeasurableSpace D] (M : Test T D (Vec 11 256) (Vec 11 256))
    (C : D → Matrix (Fin 256) (Fin 256) ℝ),
    (T, N) ∈ [(9, 39), (13, 75), (17, 120)] → M.Ok → Mldsa65 M.toParties C → Narrow M.toParties →
    M.KeyFreeChecked (1 / 2 ^ 64) → M.passHonest ≤ 10 / N

end LowerBounds.Reject.AnyLaw.Covariance
