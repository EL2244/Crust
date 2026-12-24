import Mathlib

/-!
# A pass leaks what the hidden signs lack

One signing attempt, over the reals. A run of the engine fixes the shown values and the nonce `x`. The key enters as a
*shift* `ν`, which stands for `c s`. The attempt passes with chance proportional to `exp θ` (exact Gaussian rejection),
and a pass shows the response `x + ν + ζ`, where `ζ` is the honest noise. We treat simulators that
output shown values and a response from one distribution `Ω`, whatever the shift. The claims bound from below the
relative entropy, in nats, of the real triple (shift, shown values, response) from the simulated one.

This distance includes the change that a pass makes to the distribution of the shift, which no view of one pass shows.
So it is no bound on the simulator's own loss at a shift. The claims of `Many` are, since they fix the shifts and show which
attempts pass. A test that is exact at all shifts, as here, passes with chance below `2 ^ (-2031)` at 2,816 coordinates.

The view leaves out the public key, the commitment, the challenge, the hint, range checks and rounding. A real simulator
reads the public key, and only its output on this view must not. The honest noise is fresh, normal and apart from the
test. The premise on the mean square has no slack, so a discrete or cut normal nonce at the test's own width lies just
outside.
-/

noncomputable section

namespace LowerBounds.Squares

open MeasureTheory ProbabilityTheory InformationTheory
open scoped NNReal

variable {n Run View : Type*} [Fintype n] [MeasurableSpace Run] [MeasurableSpace View]

/-- The centred normal distribution with independent coordinates, of variance `t i` in coordinate `i`. -/
def normal (t : n → ℝ≥0) : Measure (n → ℝ) := Measure.pi fun i => gaussianReal 0 (t i)

/-- The exponent `θ` of Gaussian rejection for a nonce of variance `a i` in coordinate `i`: the logarithm of the ratio of
the normal density at `x + ν` to that at `x`. -/
def logRatio (a : n → ℝ≥0) (x ν : n → ℝ) : ℝ := -∑ i, (2 * x i * ν i + ν i ^ 2) / (2 * a i)

/-- The distribution of (shift, shown values, response) on a pass. A run is drawn from `P`, the shift from the normal
distribution of variances `s` and the honest noise from that of variances `b`, all independent. The attempt passes with
chance `p₀ * exp θ` for one constant `p₀`. Given a pass, the inputs are reweighted by `exp θ`, and `p₀` cancels. -/
def passDist (P : Measure Run) (shown : Run → View) (x : Run → n → ℝ) (a b s : n → ℝ≥0) :
    Measure ((n → ℝ) × View × (n → ℝ)) :=
  ((P.prod ((normal s).prod (normal b))).tilted fun q => logRatio a (x q.1) q.2.1).map
    fun q => (q.2.1, shown q.1, x q.1 + q.2.1 + q.2.2)

/-- Given any shown values, the nonce takes at most `M` values. -/
def FewNonces {X : Type*} (shown : Run → View) (x : Run → X) (M : ℕ) : Prop :=
  ∀ v, (x '' {r | shown r = v}).ncard ≤ M

/-- **The leak of one pass.** The nonce has `K` coordinates and mean square at least `a` a coordinate, the honest noise has
variance `a / Γ`, and the shift has variance `e * a`. If the nonce takes at most `M` values given what is shown, every
simulated triple is at least `κ (K/2 · ln (1 + Γ) - ln M)` from the real one, with `κ = h / (1 + h)` and `h = e (1 + 1/Γ)`. -/
def LeakClaim : Prop :=
  ∀ (Run View : Type) [Fintype Run] [MeasurableSpace Run] [DiscreteMeasurableSpace Run]
    [Fintype View] [MeasurableSpace View] [DiscreteMeasurableSpace View]
    (K M : ℕ) (P : Measure Run) [IsProbabilityMeasure P] (shown : Run → View) (x : Run → Fin K → ℝ)
    (a Γ e : ℝ≥0), 0 < a → 0 < Γ → 0 < e →
    FewNonces shown x M →
    (K : ℝ) * a ≤ ∫ r, ∑ i, x r i ^ 2 ∂P →
    ∀ (Ω : Measure (View × (Fin K → ℝ))) [IsProbabilityMeasure Ω],
      let h : ℝ := e * (1 + 1 / Γ)
      ENNReal.ofReal (h / (1 + h) * (K / 2 * Real.log (1 + Γ) - Real.log M)) ≤
        klDiv (passDist P shown x (fun _ => a) (fun _ => a / Γ) (fun _ => e * a)) ((normal fun _ => e * a).prod Ω)

/-- **The leak, with a width for each coordinate.** Coordinate `i` of the nonce has mean square at least `a i` and gets
honest noise of variance `b i`, as for the two parts of an ML-DSA nonce. The shift has variance
`h * a i ^ 2 / (a i + b i)` there. The capacities `1/2 · ln (1 + a i / b i)` add up. -/
def LeakWidthsClaim : Prop :=
  ∀ (Run View : Type) [Fintype Run] [MeasurableSpace Run] [DiscreteMeasurableSpace Run]
    [Fintype View] [MeasurableSpace View] [DiscreteMeasurableSpace View]
    (K M : ℕ) (P : Measure Run) [IsProbabilityMeasure P] (shown : Run → View) (x : Run → Fin K → ℝ)
    (a b : Fin K → ℝ≥0) (h : ℝ≥0), (∀ i, 0 < a i) → (∀ i, 0 < b i) → 0 < h →
    FewNonces shown x M →
    (∀ i, (a i : ℝ) ≤ ∫ r, x r i ^ 2 ∂P) →
    ∀ (Ω : Measure (View × (Fin K → ℝ))) [IsProbabilityMeasure Ω],
      let s : Fin K → ℝ≥0 := fun i => h * a i ^ 2 / (a i + b i)
      ENNReal.ofReal (h / (1 + h) * (∑ i, Real.log (1 + a i / b i) / 2 - Real.log M)) ≤
        klDiv (passDist P shown x a b s) ((normal s).prod Ω)

end LowerBounds.Squares

end
