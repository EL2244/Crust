import LowerBounds.Squares.Statement.Leak

/-!
# Simulators that show normal responses

Some proofs simulate a pass by a fresh normal response. For them the price needs no condition on the test or on the
shifts: the test may be clipped or of any other form, as long as it does not read the honest noise, and the shifts may be
those of one real key. The challenges then count among the shown values. A simulator that runs the engine's own nonce
at shift zero is not of this kind. The claim takes the number of nonces as given, and is not joined to an engine.
-/

noncomputable section

namespace LowerBounds.Squares

open MeasureTheory InformationTheory
open scoped NNReal

variable {n J Run View : Type*} [Fintype n] [Fintype J] [MeasurableSpace Run] [MeasurableSpace View]

/-- An attempt that passes with chance `q` and then shows `m` plus normal noise of variances `b`. -/
def outcome (b : n → ℝ≥0) (q : ℝ) (m : n → ℝ) : Measure (Bool × (n → ℝ)) :=
  ENNReal.ofReal q • (normal b).map (fun ζ => (true, m + ζ)) + ENNReal.ofReal (1 - q) • Measure.dirac (false, 0)

/-- The real view. In run `r`, attempt `j` passes with chance `q r j` and has nonce plus shift `m r j`. -/
def realView (P : Measure Run) (shown : Run → View) (q : Run → J → ℝ) (m : Run → J → n → ℝ) (b : n → ℝ≥0) :
    Measure (View × (J → Bool × (n → ℝ))) :=
  P.bind fun r => (Measure.pi fun j => outcome b (q r j) (m r j)).map (Prod.mk (shown r))

/-- The simulated view: shown values and passes come from any distribution `ω`, and each pass shows a fresh normal
response of variances `c`. -/
def normalView (ω : Measure (View × (J → Bool))) (c : n → ℝ≥0) : Measure (View × (J → Bool × (n → ℝ))) :=
  ω.bind fun l => (Measure.pi fun j => outcome c (if l.2 j then 1 else 0) 0).map (Prod.mk l.1)

/-- **Normal simulators.** Let `Q` be the mean number of passes. If nonce plus shift takes at most `M` values given what is
shown, and the real view is within `L` nats of a view with normal responses, then `ln M` is at least the capacity of `Q`
passes less `Q K t / 4 + L (1 + 1/t)`, for each `t > 0`. The best `t` makes this `L + √(L Q K)`. -/
def NormalSimulatorClaim : Prop :=
  ∀ (Run View : Type) [Fintype Run] [MeasurableSpace Run] [DiscreteMeasurableSpace Run]
    [Fintype View] [MeasurableSpace View] [DiscreteMeasurableSpace View]
    (J K M : ℕ) (P : Measure Run) [IsProbabilityMeasure P] (shown : Run → View)
    (q : Run → Fin J → ℝ) (m : Run → Fin J → Fin K → ℝ) (b c : Fin K → ℝ≥0) (L t : ℝ),
    (∀ i, 0 < b i) → (∀ i, 0 < c i) → (∀ r j, 0 ≤ q r j) → (∀ r j, q r j ≤ 1) → 0 ≤ L → 0 < t →
    FewNonces shown m M →
    ∀ (ω : Measure (View × (Fin J → Bool))) [IsProbabilityMeasure ω],
      klDiv (realView P shown q m b) (normalView ω c) ≤ ENNReal.ofReal L →
      let Q := ∑ j, ∫ r, q r j ∂P
      Q * (∑ i, Real.log (c i / b i) / 2) - Q * K * t / 4 - L * (1 + 1 / t) ≤ Real.log M

end LowerBounds.Squares

end
