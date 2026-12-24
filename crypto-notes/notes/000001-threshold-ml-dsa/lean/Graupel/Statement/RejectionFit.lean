import Graupel.Statement.Rejection
/-! # Graupel: the rejection test fits the abstract theorem

`Graupel.Statement.RejectionAbstract` bounds a game whose nonce comes from a modelled source and whose tests meet stated
tolerances. This file states that Graupel's own block and test, on uniform residues, are such a source and such tests.

The hidden state of a block holds the four residues behind each input of the mixing and the sign of each mixed value.
At the 168 places whose signs the masks read, it holds fresh uniform signs in place of the real ones. No nonce reads
those places, so the state still fixes the seven nonces. It does not fix the noise `E` or the mask `r` of an attempt,
which are the test's own coins. A test's chances to show a value with accept or with reject are taken over the blocks
that have a given hidden state.

* `Mixes`, `IsSource` and `Nonces`: the nonces are a source in the sense of the abstract theorem.
* `Places`, `Independent` and `MaskNearUniform`: given the hidden state, the seven noises and seven masks are independent.
* `Meets`: on covered challenges the chances meet the tolerances, with the simulator's public distribution and rates.
* `NearCovered` and `DealerCovered`: a `Γ` near its centre, the dealer's among them, covers all good challenges.
* `Joins`: at such a `Γ`, a bound of the abstract theorem's form on these tests, with any constants, passes to the game on
  attempts of `Graupel.Statement.Rejection`.
* `Joined`: the bound for the real test. `Graupel.Proof.Fit.Join` derives it from `Abstract.Claim`, `Mixes`, `IsSource`,
  `Meets` and `Joins` alone, and derives `Simulates` from it at the dealer's `Γ`. The other claims say why `Joins` holds.

Ideal here: the residues are uniform. The claims are on the values in the clear of `Graupel.Statement.Plain`, which the
circuit computes only by the premise on the evaluator. `Joins` and `Joined` have the model of the game on attempts: exact
Gaussian noise that is wide enough, a classical adversary that is shown no commitment `w`, and a simulator that takes its
distribution and rates as advice. The rounding error of `Γ` stays in the simulator's rate, and `ForgetsCentre` removes it
for the dealer's rounding alone. `Graupel.Witness.FitSpec` shows that the tolerances fail with no shift, with the
opposite shift, and with the real signs at the masks' places. -/
noncomputable section
namespace Graupel.Rejection.Fit
open Classical Finset Function Common MeasureTheory Graupel.Rejection.Abstract
open scoped ENNReal

/-! ## The block as a source -/
/-- One of the 20,480 mixed values: an array and an index into it. -/
abbrev Coordinate := Fin 4 × Spot
/-- The matrix of `mix` over `√20480`. Column `j` is the image of the unit vector at `j`. -/
def mixing : Matrix Coordinate Coordinate ℝ := fun i j =>
  (mix (fun w s => if (w, s) = j then 1 else 0) i.1 i.2 : ℤ) / √20480
/-- Attempt `k` lies on the eleven rows that hold the polynomials of its nonce. -/
def layout : Layout Coordinate (Fin 7) where
  I k := {i | ∃ j, noncePlace k j = (i.1, i.2.1)}
  disj k k' h := disjoint_filter.2 fun _ _ ⟨j, e⟩ ⟨j', e'⟩ =>
    h ((by decide +kernel : ∀ k j k' j', noncePlace k j = noncePlace k' j' → k = k') k j k' j' (e.trans e'.symm))
  rep k := ((noncePlace k 0).1, (noncePlace k 0).2, 0)
  rep_mem _ := mem_filter.2 ⟨mem_univ _, 0, rfl⟩
/-- The place of one of the two signs behind bit `i` of the mask of attempt `k`. -/
def maskPlace (m : Fin 7 × Fin 12 × Bool) : Coordinate := (3, maskSpot m.1 m.2.1 m.2.2)
/-- The residues of a block, and 168 fresh signs. -/
abbrev Draw := Residues × (Fin 7 × Fin 12 × Bool → Bool)
/-- The block of the residues `φ`, as in `idealBlock`. -/
def plain (φ : Residues) : PlainBlock := fun j t π => stepMaps π (φ j t π)
/-- The two residues that `W_n` looks up at `s`, in `step0` and in `step1`. -/
def lookUps (φ : Residues) (n : Fin 9) (s : Spot) : ZP × ZP :=
  (entry φ ⟨n % 3, by omega⟩ s ⟨n / 3, by omega⟩, entry φ ⟨n % 3, by omega⟩ s ⟨3 + n / 3, by omega⟩)
/-- The hidden state: the block's signs, with the fresh ones at the masks' places, and the residues of `mixInput`. -/
def hidden (ω : Draw) : Hidden Coordinate :=
  (extend maskPlace ω.2 fun i => decide (signs (plain ω.1) i.1 i.2 = 1),
    fun i => (lookUps ω.1 ⟨2 * i.1, by omega⟩ i.2, lookUps ω.1 ⟨2 * i.1 + 1, by omega⟩ i.2))
/-- The distribution of the signs of the hidden state, by its density against the uniform one. -/
def signDensity : Signs Coordinate where
  φ ε := 2 ^ Fintype.card Coordinate * ((unif Draw).map (fun ω => (hidden ω).1) ε).toReal
  nonneg _ := by positivity
  mean := by
    rw [Abstract.average, ← mul_sum, ← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _,
      ← tsum_fintype (L := .unconditional _), PMF.tsum_coe, ENNReal.toReal_one, mul_one, div_self (by positivity)]
/-- The source of the abstract theorem at Graupel's matrix and signs. -/
def blockSource : Source (Hidden Coordinate) Coordinate := source mixing signDensity
/-- The chance of an event on the block, given the hidden state `ξ`. Each state has positive weight (`IsSource`). -/
def chanceGiven (ξ : Hidden Coordinate) (E : PlainBlock → Prop) : ℝ :=
  (chance (given (unif Draw) (hidden · = ξ)) fun ω => E (plain ω.1)).toReal
/-- The standard deviations `σ_x` of the two parts of `κ x`, about 86,354.6 and 14,392.4. -/
def nonceWidth : ℝ × ℝ :=
  (q * 197256 / P4 * √(12531020 / 769 * 20480), q * 32876 / P4 * √(12531020 / 769 * 20480))
/-- Coefficient `a` of polynomial `j` of `y` in the abstract theorem's units: times `ρ` over the width of its part. -/
def inUnits (y : RealPair) : Fin (5 + 6) → Fin 256 → ℝ :=
  Fin.addCases (fun j a => rho * y.1 (finProdFinEquiv (j, a)) / nonceWidth.1)
    fun j a => rho * y.2 (finProdFinEquiv (j, a)) / nonceWidth.2
/-- `y` in those units on the coordinates of attempt `k`, and 0 elsewhere. -/
def placed (k : Fin 7) (y : RealPair) (i : Coordinate) : ℝ := ∑ j with noncePlace k j = (i.1, i.2.1), inUnits y j i.2.2

/-! ## The real test as a family of tests -/
/-- `θ_Γ = ⟨e(c), Γ - Γ̄⟩ / L`. The rounding error of `Γ` moves the opened value by `-L θ_Γ`. -/
def gammaOffset (s : Pair) (Γ : Gamma) (c : Challenge) : ℝ := slope * ∑ k, autocorrelation c k * (Γ k - gammaCentre s k)
/-- The challenge is good and `|θ_Γ| ≤ 6.117467 · 10⁻⁵`. -/
def Covered (s : Pair) (Γ : Gamma) (c : Challenge) : Prop := GoodChallenge c ∧ |gammaOffset s Γ c| ≤ 6.117467e-5
/-- The value and the accept bit that attempt `k` shows, as in `real`. -/
def verdict (s : Pair) (Γ : Gamma) (k : Fin 7) (c : Challenge) (b : PlainBlock) : Fin P4 × Bool :=
  let v := rejectionTest b k c s Γ
  (v.1, v.2 (rangeOf v.1))
/-- Graupel's tests at the key `s` and at `Γ`. An action is a covered challenge `c`, and its shift is `c s`. Its public
distribution and rate are the simulator's, and its true chances are those of the real test given the hidden state. -/
def tests (s : Pair) (Γ : Gamma) : Tests layout {c // Covered s Γ c} (Fin P4) (Hidden Coordinate) where
  v k c := placed k (challengeTimes c s)
  supp _ _ _ h := sum_eq_zero fun j e => absurd (mem_filter.2 ⟨mem_univ _, j, (mem_filter.1 e).2⟩) h
  P0 _ _ v := (valueDistribution v).toReal
  g _ c v := acceptRate v * Real.exp (-gammaOffset s Γ c)
  pa k c v ξ := chanceGiven ξ (verdict s Γ k c · = (v, true))
  pr k c v ξ := chanceGiven ξ (verdict s Γ k c · = (v, false))

/-! ## The claims -/
/-- `mix` is the linear map of `mixing`, which is orthogonal with entries `± 1 / √20480`. -/
def Mixes : Prop := Flat mixing ∧ ∀ t i, (mix t i.1 i.2 : ℝ) = √20480 * ∑ j, mixing i j * t j.1 j.2
/-- The signs are near uniform. The hidden state has the distribution of the source, so its residues are uniform and
independent of its signs. The block of a draw is that of the game on attempts. -/
def IsSource : Prop := NearUniform signDensity ∧ (∀ ξ, (unif Draw).map hidden ξ = .ofReal (blockSource.w ξ)) ∧
  (unif Draw).map (fun ω => plain ω.1) = idealBlock
/-- On the coordinates of attempt `k`, the nonce of the source is the scaled nonce `κ x` of the block. -/
def Nonces : Prop :=
  ∀ ω k, Abstract.restrict (layout.I k) (blockSource.x (hidden ω)) = placed k (scaledNonce (nonce (plain ω.1) k))
/-- Each look-up and each quarter reads a residue of its own. The polynomials of the nonces lie on distinct rows. The
masks read distinct signs, off those rows. The noises read distinct entries of `W₈`, which `mixInput` does not read. -/
def Places : Prop := (Bijective fun (φ : Residues) z s i => entry φ z s i) ∧ Injective (uncurry noncePlace) ∧
  Injective maskPlace ∧ (∀ m k, maskPlace m ∉ layout.I k) ∧ Injective (uncurry noiseSpot)
/-- Given the hidden state, the seven noises modulo `P ^ 4` and the seven masks are independent, and each noise has the
distribution `noiseChance`, which does not read the state. -/
def Independent : Prop := ∀ ξ (e : Fin 7 → Fin P4) (r : Fin 7 → ℕ),
  chanceGiven ξ (fun b => ∀ k, modP4 (exponentialNoise b k) = e k ∧ maskBits b k = r k) =
    ∏ k, noiseChance (e k) * chanceGiven ξ (maskBits · k = r k)
/-- Given the hidden state, the twelve bits of a mask are uniform within `1 ± 2.4 · 10⁻¹⁶`. -/
def MaskNearUniform : Prop := ∀ ξ k, ∀ r < 2 ^ 12, |2 ^ 12 * chanceGiven ξ (maskBits · k = r) - 1| ≤ 2.4e-16
/-- For each key that passes the test and each `Γ`, the tests meet the tolerances of the abstract theorem with shifts of
norm at most `0.06115 ρ`, the window ending at `8.6 · 0.06115` and rates of at most 0.56743. So they are `Fair`. -/
def Meets : Prop := ∀ s Γ, KeyTest s → Fair blockSource (tests s Γ) ∧ ∃ zt,
  FairWithin blockSource rho 0.06115 (8.6 * 0.06115) (16.8 * 0.06115) 0.56743 0.9602 (3 / 2 ^ 45) (17 / 2 ^ 39)
    (33 / 2 ^ 38) (1 / 2 ^ 32) (1 / 2 ^ 50) (1 / 2 ^ 41) (tests s Γ) zt
/-- A `Γ` within distance 109,000 of its centre covers each good challenge. -/
def NearCovered : Prop := ∀ s (Γ : Gamma), ∑ k, (Γ k - gammaCentre s k) ^ 2 ≤ 109000 ^ 2 → ∀ c, GoodChallenge c →
  Covered s Γ c
/-- At the dealer's `Γ`, each good challenge has `|θ_Γ| ≤ 2 ^ -22.4` and is covered. -/
def DealerCovered : Prop := ∀ s, ∀ Γ ∈ (roundedGamma (gammaCentre s)).support, ∀ c, GoodChallenge c →
  |gammaOffset s Γ c| ≤ 2 ^ (-22.4 : ℝ) ∧ Covered s Γ c

/-! ## The step to the game on attempts -/
/-- The conclusion of `Abstract.Claim` at these tests, with the factor `a` for a block, the factor `b` for an attempt
and the term `t` for a block. -/
def AbstractBound (s : Pair) (Γ : Gamma) (a b t : ℝ) : Prop :=
  ∀ (β : Type) [Fintype β] [DecidableEq β] (A₀ : Type) [MeasurableSpace A₀] (μ : Measure A₀) [IsProbabilityMeasure μ]
    (ch : ∀ n, Past A₀ (Fin P4) Coordinate n → Move β (Fin 7) {c // Covered s Γ c}) (hch : ∀ n, Measurable (ch n)),
  Legal ch → ∀ T M, (∀ h, #(used ch T h) ≤ M) → ∀ E, MeasurableSet E →
    process blockSource rho (tests s Γ) μ ch hch T E ≤
      .ofReal ((a ^ min (Fintype.card β) M * b ^ M) ^ (1 / 450 : ℝ)) *
          process blockSource rho (tests s Γ).simulated μ ch hch T E ^ (449 / 450 : ℝ) +
        (min (Fintype.card β) M : ℕ) * .ofReal t
/-- The bound of `Simulates` at `s` and `Γ`, with those constants. -/
def AttemptsBound (s : Pair) (Γ : Gamma) (a b t : ℝ) : Prop := ∀ blockCap attemptCap B,
  (attempts blockCap attemptCap (real s Γ)).chance B ≤
    (a ^ min blockCap attemptCap * b ^ attemptCap) ^ (1 / 450 : ℝ) *
      (attempts blockCap attemptCap
        (simulated valueDistribution acceptRate fun k => Γ k - gammaCentre s k)).chance B ^ (449 / 450 : ℝ) +
    (min blockCap attemptCap : ℕ) * t
/-- The joining step, for all constants. Each position is used once, so its noise and mask may be drawn at its use, given
the hidden state. The noisy response is a randomised function of the abstract one, the same in both games. -/
def Joins : Prop := ∀ s Γ, KeyTest s → (∀ c, GoodChallenge c → Covered s Γ c) → ∀ a b t, 0 ≤ a → 0 ≤ b → 0 ≤ t →
  AbstractBound s Γ a b t → AttemptsBound s Γ a b t
/-- The joined bound, for each key that passes the test and each `Γ` that covers all good challenges. -/
def Joined : Prop := ∀ s Γ, KeyTest s → (∀ c, GoodChallenge c → Covered s Γ c) →
  AttemptsBound s Γ blockFactor attemptFactor blockTerm

/-- **The test fits.** -/
def Claim : Prop := Mixes ∧ IsSource ∧ Nonces ∧ Places ∧ Independent ∧ MaskNearUniform ∧ Meets ∧ NearCovered ∧
  DealerCovered ∧ Joins ∧ Joined
end Graupel.Rejection.Fit
