import Mathlib.Probability.Distributions.Gaussian.Real
/-! # A cut on one coordinate lifts the pass rate (Lemma 9 of `proofs/lower-bounds/reject.md`)

Let `Z` be a real coordinate that the corrupt parties can read, such as the projection of an honest party's
normalised nonce piece on its shift, and let a test pass with chance `p`. If the passes move the mean of `Z` up to
its mean above some `x`, then the factors by which cuts `Z > θ` raise the pass chance have a supremum of at least
`1 / Pr[Z > x]`. For a standard normal `Z` the proofs write this factor as `e^{Λ(b)}`, where `Λ(b) = -ln Pr[Z > x]` at
the `x` with `E[Z | Z > x] = b` (on the lower tail with mean `-b` it is the same, by symmetry). The claims speak of `x`,
and do not show that each `b > 0` has such an `x`.

This is a lemma of probability. The attack on Gaussian pieces that uses it rests on a heuristic, and its other steps
are in the proof of Theorem 10 of `proofs/lower-bounds/reject.md`: the normal projection given earlier cuts, the descent over the parties, and Jensen's inequality for `Λ`.

The distribution of `Z` is `μ`. Its distribution on a pass is `ν`, unnormalised: `ν S` is the chance that the test passes and `Z`
lies in `S`, so `ν univ = p`. Nothing else about the test is used, and `μ` may be any distribution with a mean. -/
namespace LowerBounds.Reject.Lift
open MeasureTheory Set

/-- No cut `Z > θ` raises the pass chance by more than the factor `r`: `Pr[pass, Z > θ] ≤ r Pr[pass] Pr[Z > θ]`. -/
def CutsLiftAtMost (μ ν : Measure ℝ) (r : ℝ) : Prop :=
  ∀ θ, (ν (Ioi θ)).toReal ≤ r * (ν univ).toReal * (μ (Ioi θ)).toReal

/-- **The mean on a pass is at most a tail mean.** If no cut lifts the pass chance more than `r` times, then for
every `q`, `E[Z; pass] ≤ Pr[pass] (q + r E[(Z - q)⁺])`. At the `q` with `r Pr[Z > q] = 1` the right side is
`Pr[pass]` times the mean of the top fraction `1/r` of `Z`. -/
def TailMean : Prop :=
  ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsFiniteMeasure ν] (r q : ℝ), 0 ≤ r →
    Integrable id μ → Integrable id ν → CutsLiftAtMost μ ν r →
    ∫ z, z ∂ν ≤ (ν univ).toReal * (q + r * ∫ z, max (z - q) 0 ∂μ)

/-- **A cut lifts the pass rate.** Let `Pr[Z > x] > 0` and `p > 0`. If the mean of `Z` on a pass is at least its mean
above `x`, every factor `r` that bounds the lift of all cuts has `r ≥ 1 / Pr[Z > x]`. -/
def CutLifts : Prop :=
  ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsFiniteMeasure ν] (r x : ℝ), 0 ≤ r →
    Integrable id μ → Integrable id ν → 0 < (μ (Ioi x)).toReal → 0 < (ν univ).toReal →
    (∫ z in Ioi x, z ∂μ) / (μ (Ioi x)).toReal * (ν univ).toReal ≤ ∫ z, z ∂ν →
    CutsLiftAtMost μ ν r → 1 ≤ r * (μ (Ioi x)).toReal

/-- **The same for a standard normal coordinate**, the form that the attack on Gaussian pieces uses. -/
def GaussianCutLifts : Prop :=
  ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (r x : ℝ), 0 ≤ r → Integrable id ν → 0 < (ν univ).toReal →
    (∫ z in Ioi x, z ∂ProbabilityTheory.gaussianReal 0 1) /
        (ProbabilityTheory.gaussianReal 0 1 (Ioi x)).toReal * (ν univ).toReal ≤ ∫ z, z ∂ν →
    CutsLiftAtMost (ProbabilityTheory.gaussianReal 0 1) ν r →
    1 ≤ r * (ProbabilityTheory.gaussianReal 0 1 (Ioi x)).toReal

/-- **The bound is reached.** The test that passes exactly when `Z > x` lifts no cut more than `1 / Pr[Z > x]` times,
and it meets the premise on the mean with equality, since its passes are the part of `μ` above `x`. -/
def CutIsTight : Prop :=
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ), 0 < (μ (Ioi x)).toReal →
    CutsLiftAtMost μ (μ.restrict (Ioi x)) (μ (Ioi x)).toReal⁻¹ ∧
    ∫ z, z ∂(μ.restrict (Ioi x)) = (∫ z in Ioi x, z ∂μ) / (μ (Ioi x)).toReal * (μ.restrict (Ioi x) univ).toReal

end LowerBounds.Reject.Lift
