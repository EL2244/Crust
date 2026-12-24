import LowerBounds.Squares.Statement.Engine

/-!
# Many attempts, and a test that is exact on short shifts alone

A test that is exact at every shift must pass with tiny chance, so here it is exact on short shifts alone. `J` attempts
share one run of the engine, which fixes all nonces before any test. A proof of security gives one simulated
distribution `Ω` of the view (shown values, which attempts passed, and their responses) that is within `L` nats of the
real view, for every list of short shifts. The claims say how many nonces must then fit the shown values.

The test is ideal: a built test is exact only up to a small relative error, and the claims have no term for it. They bind
a proof whose rejection step also holds for an exact test. The shifts are free real vectors, one for each attempt, which
no key makes. So the claims bind a style of proof, with one lemma for all short real shifts. An engine that uses its
signs again after a failure lies outside, and only `Normal` reaches it.

The number `h` sets the variance `h * a ^ 2 / (a + b)` of a prior on shifts that the proof of the bound chooses, `g` bounds `1 + 1/Γ`, and `ℓ` is
the capacity at the ratio `h Γ`.
-/

noncomputable section

namespace LowerBounds.Squares

open MeasureTheory InformationTheory
open scoped NNReal

variable {n J Run View : Type*} [Fintype n] [Fintype J] [MeasurableSpace Run] [MeasurableSpace View]

/-- The squared length of `v`, with coordinate `i` measured in units of the nonce's standard deviation there. -/
def relSq (a : n → ℝ≥0) (v : n → ℝ) : ℝ := ∑ i, v i ^ 2 / a i

/-- One attempt with nonce `x` and shift `ν`. It passes with chance `p₀ * exp θ` and then shows `x + ν + ζ` for fresh
honest noise `ζ`. Otherwise it shows that it failed. -/
def attempt (a b : n → ℝ≥0) (p₀ : ℝ) (x ν : n → ℝ) : Measure (Bool × (n → ℝ)) :=
  ENNReal.ofReal (p₀ * Real.exp (logRatio a x ν)) • (normal b).map (fun ζ => (true, x + ν + ζ)) +
    ENNReal.ofReal (1 - p₀ * Real.exp (logRatio a x ν)) • Measure.dirac (false, 0)

/-- The view of all attempts at fixed shifts: the shown values, and the outcomes, which are independent given the run. -/
def viewDist (P : Measure Run) (shown : Run → View) (x : Run → J → n → ℝ) (a b : n → ℝ≥0) (p₀ : ℝ) (ν : J → n → ℝ) :
    Measure (View × (J → Bool × (n → ℝ))) :=
  P.bind fun r => (Measure.pi fun j => attempt a b p₀ (x r j) (ν j)).map (Prod.mk (shown r))

/-- A bound on the chance that a normal shift is longer than `B`, also on a pass: about `2 ^ (-0.9 K)` when
`h = B ^ 2 / (4 K)` and `B * Y` is small beside `K`. -/
def tail (K : ℕ) (h B Y : ℝ) : ℝ := Real.exp (-B ^ 2 / (4 * h) + K / 2 * Real.log 2 + h * Y ^ 2)

/-- The error term: at most `τ * (1 + τ) ^ J`, for the tail bound `τ`, times a polynomial in `1 / h` and the other sizes. -/
def slack (J K : ℕ) (τ h g B Y ℓ : ℝ) : ℝ :=
  J * τ * (1 + (1 + τ) ^ J * (J * (g * B ^ 2 / (2 * h) + ℓ) + K + 2 * h * Y ^ 2 + ℓ))

/-- What the passes owe: the share `h / (1 + h)` of the capacity `cap` of each of `J * p₀` passes, less `ln M`, up to factors
that are near 1 when `J * τ` and `K * h ^ 2` are small. -/
def owed (J K M : ℕ) (τ h p₀ cap : ℝ) : ℝ :=
  h / (1 + h) * ((1 - J * τ) * Real.exp (-K * h ^ 2 / 2) * (J * p₀) * cap - (1 + τ) ^ J * Real.log M)

/-- **Many attempts.** Each nonce has `K` coordinates, mean square at least `a` a coordinate and length at most `Y`
standard deviations. The honest noise has variance `a / Γ`. The test is exact on shifts of length at most `B`, and
`J * p₀` is the mean number of passes at shift zero. For each `h > 0` with `τ ≤ 1`, the loss `L` of a proof that covers all
short shifts is at least `h / (1 + h)` times the capacity of all passes less `ln M`, up to the factors of `owed` and an
error term. The factors are near 1 when `J * τ` and `K * h ^ 2` are small. -/
def ManyClaim : Prop :=
  ∀ (Run View : Type) [Fintype Run] [MeasurableSpace Run] [DiscreteMeasurableSpace Run]
    [Fintype View] [MeasurableSpace View] [DiscreteMeasurableSpace View]
    (J K M : ℕ) (P : Measure Run) [IsProbabilityMeasure P] (shown : Run → View) (x : Run → Fin J → Fin K → ℝ)
    (a Γ h : ℝ≥0) (p₀ B Y L : ℝ), 0 < a → 0 < Γ → 0 < h → 0 ≤ p₀ → 0 ≤ L →
    FewNonces shown x M →
    (∀ j, (K : ℝ) ≤ ∫ r, relSq (fun _ => a) (x r j) ∂P) →
    (∀ r j, relSq (fun _ => a) (x r j) ≤ Y ^ 2) →
    (∀ r j ν, relSq (fun _ => a) ν ≤ B ^ 2 → p₀ * Real.exp (logRatio (fun _ => a) (x r j) ν) ≤ 1) →
    ∀ (Ω : Measure (View × (Fin J → Bool × (Fin K → ℝ)))) [IsProbabilityMeasure Ω],
      (∀ ν : Fin J → Fin K → ℝ, (∀ j, relSq (fun _ => a) (ν j) ≤ B ^ 2) →
        klDiv (viewDist P shown x (fun _ => a) (fun _ => a / Γ) p₀ ν) Ω ≤ ENNReal.ofReal L) →
      let τ := tail K h B Y
      τ ≤ 1 →
      owed J K M τ h p₀ (K / 2 * Real.log (1 + Γ)) ≤
        L + slack J K τ h (1 + 1 / Γ) B Y (K / 2 * Real.log (1 + h * Γ))

/-- **Many attempts, with a width for each coordinate.** The number `g` bounds `1 + b i / a i`. -/
def ManyWidthsClaim : Prop :=
  ∀ (Run View : Type) [Fintype Run] [MeasurableSpace Run] [DiscreteMeasurableSpace Run]
    [Fintype View] [MeasurableSpace View] [DiscreteMeasurableSpace View]
    (J K M : ℕ) (P : Measure Run) [IsProbabilityMeasure P] (shown : Run → View) (x : Run → Fin J → Fin K → ℝ)
    (a b : Fin K → ℝ≥0) (h : ℝ≥0) (g p₀ B Y L : ℝ), (∀ i, 0 < a i) → (∀ i, 0 < b i) → 0 ≤ g →
    (∀ i, (a i : ℝ) + b i ≤ g * a i) → 0 < h → 0 ≤ p₀ → 0 ≤ L →
    FewNonces shown x M →
    (∀ j i, (a i : ℝ) ≤ ∫ r, x r j i ^ 2 ∂P) →
    (∀ r j, relSq a (x r j) ≤ Y ^ 2) →
    (∀ r j ν, relSq a ν ≤ B ^ 2 → p₀ * Real.exp (logRatio a (x r j) ν) ≤ 1) →
    ∀ (Ω : Measure (View × (Fin J → Bool × (Fin K → ℝ)))) [IsProbabilityMeasure Ω],
      (∀ ν : Fin J → Fin K → ℝ, (∀ j, relSq a (ν j) ≤ B ^ 2) →
        klDiv (viewDist P shown x a b p₀ ν) Ω ≤ ENNReal.ofReal L) →
      let τ := tail K h B Y
      τ ≤ 1 →
      owed J K M τ h p₀ (∑ i, Real.log (1 + a i / b i) / 2) ≤
        L + slack J K τ h g B Y (∑ i, Real.log (1 + h * a i / b i) / 2)

/-- **Many attempts, for a proof that bounds the chance of each event**, as Rényi arguments do: each event has real chance
at most `C * (simulated chance) ^ ι + ε`. A test that clips `θ` at `ϑ` is covered with `B = ϑ / Y`, since nothing is clipped on
such shifts. -/
def EventsClaim : Prop :=
  ∀ (Run View : Type) [Fintype Run] [MeasurableSpace Run] [DiscreteMeasurableSpace Run]
    [Fintype View] [MeasurableSpace View] [DiscreteMeasurableSpace View]
    (J K M : ℕ) (P : Measure Run) [IsProbabilityMeasure P] (shown : Run → View) (x : Run → Fin J → Fin K → ℝ)
    (a Γ h : ℝ≥0) (p₀ B Y C ι ε : ℝ), 0 < a → 0 < Γ → 0 < h → 0 ≤ p₀ → 0 ≤ C → 0 < ι → ι ≤ 1 → 0 ≤ ε →
    FewNonces shown x M →
    (∀ j, (K : ℝ) ≤ ∫ r, relSq (fun _ => a) (x r j) ∂P) →
    (∀ r j, relSq (fun _ => a) (x r j) ≤ Y ^ 2) →
    (∀ r j ν, relSq (fun _ => a) ν ≤ B ^ 2 → p₀ * Real.exp (logRatio (fun _ => a) (x r j) ν) ≤ 1) →
    ∀ (Ω : Measure (View × (Fin J → Bool × (Fin K → ℝ)))) [IsProbabilityMeasure Ω],
      (∀ ν : Fin J → Fin K → ℝ, (∀ j, relSq (fun _ => a) (ν j) ≤ B ^ 2) → ∀ E, MeasurableSet E →
        (viewDist P shown x (fun _ => a) (fun _ => a / Γ) p₀ ν).real E ≤ C * Ω.real E ^ ι + ε) →
      let τ := tail K h B Y
      let ℓ := K / 2 * Real.log (1 + h * Γ)
      τ ≤ 1 →
      owed J K M τ h p₀ (K / 2 * Real.log (1 + Γ)) ≤
        C / ι + ε * (J * ((1 + 1 / Γ) * B ^ 2 / (2 * h) + ℓ)) + slack J K τ h (1 + 1 / Γ) B Y ℓ

/-- **A bound on events, with a width for each coordinate.** -/
def EventsWidthsClaim : Prop :=
  ∀ (Run View : Type) [Fintype Run] [MeasurableSpace Run] [DiscreteMeasurableSpace Run]
    [Fintype View] [MeasurableSpace View] [DiscreteMeasurableSpace View]
    (J K M : ℕ) (P : Measure Run) [IsProbabilityMeasure P] (shown : Run → View) (x : Run → Fin J → Fin K → ℝ)
    (a b : Fin K → ℝ≥0) (h : ℝ≥0) (g p₀ B Y C ι ε : ℝ), (∀ i, 0 < a i) → (∀ i, 0 < b i) → 0 ≤ g →
    (∀ i, (a i : ℝ) + b i ≤ g * a i) → 0 < h → 0 ≤ p₀ → 0 ≤ C → 0 < ι → ι ≤ 1 → 0 ≤ ε →
    FewNonces shown x M →
    (∀ j i, (a i : ℝ) ≤ ∫ r, x r j i ^ 2 ∂P) →
    (∀ r j, relSq a (x r j) ≤ Y ^ 2) →
    (∀ r j ν, relSq a ν ≤ B ^ 2 → p₀ * Real.exp (logRatio a (x r j) ν) ≤ 1) →
    ∀ (Ω : Measure (View × (Fin J → Bool × (Fin K → ℝ)))) [IsProbabilityMeasure Ω],
      (∀ ν : Fin J → Fin K → ℝ, (∀ j, relSq a (ν j) ≤ B ^ 2) → ∀ E, MeasurableSet E →
        (viewDist P shown x a b p₀ ν).real E ≤ C * Ω.real E ^ ι + ε) →
      let τ := tail K h B Y
      let ℓ := ∑ i, Real.log (1 + h * a i / b i) / 2
      τ ≤ 1 →
      owed J K M τ h p₀ (∑ i, Real.log (1 + a i / b i) / 2) ≤
        C / ι + ε * (J * (g * B ^ 2 / (2 * h) + ℓ)) + slack J K τ h g B Y ℓ

/-- The nonce of attempt `j`, for an engine that prepares `J` nonces of `K` coordinates. -/
def Engine.attemptNonce {F Cell Run View : Type} [Field F] {J K m : ℕ} (E : Engine F Cell Run View (J * K) m)
    (r : Run) (j : Fin J) (i : Fin K) : ℝ :=
  E.nonce r (finProdFinEquiv (j, i))

/-- **The price in squares at the sizes of ML-DSA-65.** An engine prepares `J ≤ 2 ^ 64` nonces of 2,816 coordinates with `m`
hidden roots in all, and at least `2 ^ 59` attempts pass on average at shift zero. A signature shows 1,280 coordinates, and
the other 1,536 show in designs that open the commitment and publish `t`. The test is exact on shifts of length at most
`B`, which may be as small as `2 ^ (-22)`. At every list of such shifts the proof loses at most 2 nats, or bounds each event
with `C / ι ≤ 1.9` and `ε ≤ 2 ^ (-100)`. Here `ε` is for the whole view, and `ι` must pass 0.526, which excludes Rényi
order 2. Then each shown coordinate costs at least `log₂ (1 + Γ) / 2 - 0.002` roots, for one ratio `Γ` from 1 to `2 ^ 20`. -/
def PriceClaim : Prop :=
  ∀ (F Cell Run View : Type) [Field F] [Fintype Run] [MeasurableSpace Run] [DiscreteMeasurableSpace Run]
    [Fintype View] [MeasurableSpace View] [DiscreteMeasurableSpace View]
    (J m : ℕ) (E : Engine F Cell Run View (J * 2816) m) (P : Measure Run) [IsProbabilityMeasure P]
    (a Γ : ℝ≥0) (p₀ B Y : ℝ), 0 < a → 1 ≤ Γ → Γ ≤ 2 ^ 20 → J ≤ 2 ^ 64 → 2 ^ 59 ≤ J * p₀ →
    1 / 2 ^ 22 ≤ B → B ≤ 1 → 0 ≤ Y → B * Y ≤ 2816 →
    (∀ j, (2816 : ℝ) ≤ ∫ r, relSq (fun _ => a) (E.attemptNonce r j) ∂P) →
    (∀ r j, relSq (fun _ => a) (E.attemptNonce r j) ≤ Y ^ 2) →
    (∀ r j ν, relSq (fun _ => a) ν ≤ B ^ 2 → p₀ * Real.exp (logRatio (fun _ => a) (E.attemptNonce r j) ν) ≤ 1) →
    ∀ (Ω : Measure (View × (Fin J → Bool × (Fin 2816 → ℝ)))) [IsProbabilityMeasure Ω],
      ((∀ ν : Fin J → Fin 2816 → ℝ, (∀ j, relSq (fun _ => a) (ν j) ≤ B ^ 2) →
        klDiv (viewDist P E.shown E.attemptNonce (fun _ => a) (fun _ => a / Γ) p₀ ν) Ω ≤ 2) ∨
      ∃ C ι ε : ℝ, 0 ≤ C ∧ 0 < ι ∧ ι ≤ 1 ∧ C / ι ≤ 1.9 ∧ 0 ≤ ε ∧ ε ≤ 1 / 2 ^ 100 ∧
        ∀ ν : Fin J → Fin 2816 → ℝ, (∀ j, relSq (fun _ => a) (ν j) ≤ B ^ 2) → ∀ S, MeasurableSet S →
          (viewDist P E.shown E.attemptNonce (fun _ => a) (fun _ => a / Γ) p₀ ν).real S ≤ C * Ω.real S ^ ι + ε) →
      J * p₀ * 2816 * (Real.logb 2 (1 + Γ) / 2 - 0.002) ≤ m

end LowerBounds.Squares

end
