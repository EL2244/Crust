import Graupel.Statement.RejectionFit
/-! # Graupel with a lopsided key: the rejection theorem and the fit of the test

A lopsided key is wide on `s₁` and narrow on `s₂`, so its shift `c s` is shorter in the units of the nonce. The block, the
noise `E`, the mask, the scale of the log-ratio and the filters on the challenge are those of `Graupel.Statement.Plain`.
Three constants change: the bound of the key test is 4,042, the constant `E₀` is 2,844,651,925, and the window is 4 to 26.
This file states the claims of `Graupel.Statement.RejectionAbstract` and `Graupel.Statement.RejectionFit` at these constants.

* `AbstractClaim`: the rejection theorem for abstract tests, for shifts of norm at most `0.04681 ρ` and rates of at most 0.6252.
* `FullCount`: at `2 ^ 60` attempts its factor is at most `2 ^ 0.026` and its added term at most `2 ^ -136.7`.
* `Meets`: the real test at the three constants meets the tolerances, on covered challenges.
* `Joined`: the bound for the real test in the game on attempts, with the simulator's public distribution and rates.
* `Rates` and `ForgetsCentre`: the rates lie in `[0.5, 0.625138]`, and the rounding error of `Γ` may be replaced by a
  Gaussian vector.
* `Controls`: a shift other than zero occurs, and the tolerances fail if the shift is left out.

The claims hold for each integer key that passes the test, whatever its distribution. The source, the places, the
independence of noises and masks and the challenges that a `Γ` covers do not read the three constants, and
`Graupel.Rejection.Fit.Claim` states them. Ideal here, as there: the residues are uniform, the Gaussians are exact, the
values are those in the clear, the adversary is classical and is shown no commitment `w`, and the simulator takes its
distribution and rates as advice. No claim here is on forgery. -/
noncomputable section
namespace Graupel.Lopsided
open Classical Finset Function Common MeasureTheory Graupel.Rejection Graupel.Rejection.Abstract Graupel.Rejection.Fit
open scoped ENNReal

/-! ## The abstract theorem -/
/-- The factor that each block pays, `1 + 30291 / 2 ^ 72`. -/
def blockFactor : ℝ := 4722366482869645243987 / 2 ^ 72
/-- The factor that each attempt pays, `1 + 10117 / 2 ^ 74`. -/
def attemptFactor : ℝ := 18889465931478580864901 / 2 ^ 74
/-- The term that each block adds, `78925 / 2 ^ 213`, about `2 ^ -196.7`. -/
def blockTerm : ℝ := 78925 / 2 ^ 213
/-- The tolerances, for shifts of norm at most `b ρ` with `b ≤ 0.04681`. In the order of `FairWithin`: the window ends at
`Smax ≥ 9.15 b`, the bounds hold where `|θ| ≤ 16.8 b`, `g ≤ 0.6252` and `g exp Smax ≤ 0.9602`, the relative error in the
window is `3 / 2^47 + (7 / 2^40) |θ'|`, the error above it `23 / 2^41`, and the label's chance is within `1 / 2^50` of its
model, whose function `zt` has size at most `1 / 2^33` and Gaussian mean at most `55 / 2^47`. -/
def Fair {ι J V Λ Ξ : Type} [Fintype ι] [Fintype Λ] [Fintype Ξ] {Y : Layout ι J} (S : Source Ξ ι) (A : Tests Y V Λ Ξ) : Prop :=
  ∃ b Smax zt, 0 < b ∧ b ≤ 0.04681 ∧ 9.15 * b ≤ Smax ∧ FairWithin S rho b Smax (16.8 * b) 0.6252 0.9602
    (3 / 2 ^ 47) (7 / 2 ^ 40) (23 / 2 ^ 41) (1 / 2 ^ 33) (1 / 2 ^ 50) (55 / 2 ^ 47) A zt
/-- **The rejection theorem** at these tolerances, in the form of `Graupel.Rejection.Abstract.Claim`. -/
def AbstractClaim : Prop := ∀ (ι J V Λ : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Countable V]
  [Fintype Λ] (Y : Layout ι J) (U : Matrix ι ι ℝ) (σ : Signs ι) (A : Tests Y V Λ (Hidden ι)),
  Fintype.card ι = 20480 → Fintype.card J ≤ 7 → Flat U → NearUniform σ → Fair (source U σ) A →
  ∀ (β : Type) [Fintype β] [DecidableEq β] (A₀ : Type) [MeasurableSpace A₀] (μ : Measure A₀) [IsProbabilityMeasure μ]
    (ch : ∀ t, Past A₀ Λ ι t → Move β J V) (hch : ∀ t, Measurable (ch t)), Legal ch →
  ∀ T M, (∀ h, #(used ch T h) ≤ M) → ∀ E, MeasurableSet E →
    process (source U σ) rho A μ ch hch T E ≤
      .ofReal ((blockFactor ^ min (Fintype.card β) M * attemptFactor ^ M) ^ (1 / 450 : ℝ)) *
          process (source U σ) rho A.simulated μ ch hch T E ^ (449 / 450 : ℝ) +
        (min (Fintype.card β) M : ℕ) * .ofReal blockTerm
/-- Up to `2 ^ 60` attempts, the factor is at most `2 ^ 0.026` and the added term at most `2 ^ -136.7`. -/
def FullCount : Prop := ∀ blockCap attemptCap : ℕ, attemptCap ≤ 2 ^ 60 →
  (blockFactor ^ min blockCap attemptCap * attemptFactor ^ attemptCap) ^ (1 / 450 : ℝ) ≤ 2 ^ (0.026 : ℝ) ∧
    (min blockCap attemptCap : ℕ) * blockTerm ≤ 2 ^ (-136.7 : ℝ)

/-! ## The test at the three constants -/
/-- The key test with the bound 4,042: `49 a₀ + 2 √(1250 ∑ aₖ ^ 2) ≤ 4042 ^ 2`, where `0 < k < 128`. -/
def KeyTest (s : Pair) : Prop :=
  49 * (correlation 1 36 s s 0 : ℝ) + 2 * √(1250 * sideSum (correlation 1 36 s s · ^ 2)) ≤ 4042 ^ 2
/-- The accept bit at the range `g` is 1 if `g` less the cell of the mask lies in `[4, 26]` modulo 32. -/
def window (l : ℕ) (g : Fin 32) : Bool := let j := (g.val + 32 - l / 128) % 32; decide (4 ≤ j ∧ j ≤ 26)
/-- The opened value `v = E + r + L θ` modulo `P ^ 4`, with `E₀ = 2,844,651,925`, and the accept bit at each range. -/
def rejectionTest (b : PlainBlock) (k : Fin 7) (c : Challenge) (s : Pair) (γ : Gamma) : Fin P4 × (Fin 32 → Bool) :=
  (modP4 (exponentialNoise b k + logRatio (nonce b k) c s γ + mask (maskBits b k) + 2844651925), window (maskBits b k))
/-- The value and the accept bit that attempt `k` shows. -/
def verdict (s : Pair) (Γ : Gamma) (k : Fin 7) (c : Challenge) (b : PlainBlock) : Fin P4 × Bool :=
  let v := rejectionTest b k c s Γ
  (v.1, v.2 (rangeOf v.1))
/-- The real attempt: the test decides, and the response is centred at `κ x + c s`. -/
def real (s : Pair) (Γ : Gamma) : Answer := fun b k c dev u =>
  outcome (verdict s Γ k c b).1 (verdict s Γ k c b).2 dev (scaledNonce (nonce b k) + challengeTimes c s - u)

/-! ## The simulator's distributions, as in `Graupel.Statement.RejectionSimulator`

`maskTransform` and `bandDistribution` read the masks and the modulus of the plan there, which are those of the plan here. -/
/-- The plan with the offset `E₀`. At these bounds it accepts a mask exactly when `window` does. -/
def signingPlan : TestPlan := makePlan 29940457355 297323390243 2844651925 2771423214
/-- The Fourier coefficient at frequency `k` of the value at the zero key. -/
def valueTransform (k : ℕ) : ℂ :=
  coinTransform (angleOf k) * smoothingTransform (angleOf k) * maskTransform (angleOf k) *
    cis (angleOf k * signingPlan.offset)
/-- The frequencies 1 to 1,770 of the value's distribution. -/
def lowBand : Band 1770 := ⟨fun k => k.val + 1, fun k => 2 * (starRingEnd ℂ) (valueTransform (k.val + 1))⟩
/-- The largest shift that the test is built for, as a multiple of `ρ`. -/
def shiftCap : ℚ := 4681 / 100000
/-- The damping of frequency `k`: halfway between 1 and the Gaussian factor of that frequency at the largest shift. -/
def bandDamping (k : Fin 1770) : ℂ :=
  ((1 + Real.exp (-(bandAngle lowBand k ^ 2 * (natScale ^ 2 * (1 + tiltFit) ^ 2 * shiftCap ^ 2) / 2))) / 2 : ℝ)
/-- `P₀`: the distribution of the simulated value. -/
def valueDistribution : PMF (Fin P4) := bandDistribution lowBand bandDamping
/-- `g`: the rate at which the simulator accepts a value before its tilt. -/
def acceptRate (l : Fin P4) : ℝ :=
  signingPlan.acceptedMass noiseChance l / bandDensity signingPlan lowBand bandDamping l

/-! ## The fit -/
/-- The tests at the key `s` and at `Γ`, as in `Graupel.Rejection.Fit.tests`. -/
def tests (s : Pair) (Γ : Gamma) : Tests layout {c // Covered s Γ c} (Fin P4) (Hidden Coordinate) where
  v k c := placed k (challengeTimes c s)
  supp := (Fit.tests s Γ).supp
  P0 _ _ v := (valueDistribution v).toReal
  g _ c v := acceptRate v * Real.exp (-gammaOffset s Γ c)
  pa k c v ξ := chanceGiven ξ (verdict s Γ k c · = (v, true))
  pr k c v ξ := chanceGiven ξ (verdict s Γ k c · = (v, false))
/-- For each key that passes the test and each `Γ`, the tests meet the tolerances with shifts of norm at most
`0.04681 ρ`, the window ending at 0.4283125 and rates of at most 0.625138. So they are `Fair`. -/
def Meets : Prop := ∀ s Γ, KeyTest s → Fair blockSource (tests s Γ) ∧ ∃ zt,
  FairWithin blockSource rho 0.04681 0.4283125 (16.8 * 0.04681) 0.625138 0.9602 (3 / 2 ^ 47) (7 / 2 ^ 40)
    (23 / 2 ^ 41) (1 / 2 ^ 33) (1 / 2 ^ 50) (55 / 2 ^ 47) (tests s Γ) zt
/-- Real attempts against simulated ones, for each key that passes the test and each `Γ` that covers all good challenges. -/
def Joined : Prop := ∀ s Γ, KeyTest s → (∀ c, GoodChallenge c → Covered s Γ c) → ∀ blockCap attemptCap B,
  (attempts blockCap attemptCap (real s Γ)).chance B ≤
    (blockFactor ^ min blockCap attemptCap * attemptFactor ^ attemptCap) ^ (1 / 450 : ℝ) *
      (attempts blockCap attemptCap
        (simulated valueDistribution acceptRate fun k => Γ k - gammaCentre s k)).chance B ^ (449 / 450 : ℝ) +
    (min blockCap attemptCap : ℕ) * blockTerm
/-- The rates lie in `[0.5, 0.625138]`, and the simulated value is within a factor `1 ± 2⁻³⁵` of uniform. -/
def Rates : Prop := ∀ v, (0.5 ≤ acceptRate v ∧ acceptRate v ≤ 0.625138) ∧
  ENNReal.ofReal ((1 - 1 / 2 ^ 35) / P4) ≤ valueDistribution v ∧ valueDistribution v ≤ ENNReal.ofReal ((1 + 1 / 2 ^ 35) / P4)

/-- **The test fits at the lopsided key's constants.** -/
def FitClaim : Prop := Meets ∧ Joined ∧ Rates ∧ ForgetsCentre valueDistribution acceptRate

/-! ## A witness and a control -/
/-- Some key passes the test and has, at each `Γ` of the dealer, a covered challenge with `c s ≠ 0`. The proof takes a key
with one coefficient other than zero, whose shift lies far below the cap. -/
def ShiftOccurs : Prop := ∃ s, KeyTest s ∧ ∀ Γ ∈ (roundedGamma (gammaCentre s)).support, ∃ c,
  Covered s Γ c ∧ challengeTimes c s ≠ 0
/-- Control: the same chances with no shift are not fair, once a covered challenge has `c s ≠ 0`. It is shown at the zero
nonce, so it reads the norm of the shift alone. -/
def ShiftIsRead : Prop := ∀ s Γ c, KeyTest s → Covered s Γ c → challengeTimes c s ≠ 0 →
  ¬ Fair (Y := layout) blockSource { tests s Γ with v := fun _ _ _ => 0, supp := fun _ _ _ _ => rfl }
def Controls : Prop := ShiftOccurs ∧ ShiftIsRead
end Graupel.Lopsided
