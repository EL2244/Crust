import Ml87.Glaze.JointTest.Statement.Mix
-- A copy of `JointTest.Statement.Held`, cut to what is used here, with no constant changed.
/-! # A secret real draw, held as its distribution

A signer keeps real values secret (a direction, a radius) and computes discrete values from them at several steps. A program of
a game cannot draw a real number. So it holds the distribution of the secret given all that was computed from it so far.
Each step draws its discrete value from this distribution and then updates the distribution by Bayes' rule. The discrete
values have the joint distribution that one real draw would give them (`Looks`). -/
noncomputable section
namespace JointTest
open MeasureTheory
variable {X β γ : Type} [MeasurableSpace X] [Inhabited β] [Inhabited γ]

/-- The distribution of the secret once the value `b` was drawn from `k x`. -/
def posterior (μ : Measure X) (k : X → PMF β) (b : β) : Measure X := (mix μ k b)⁻¹ • μ.withDensity (k · b)

/-- Draws a value from `k x` for a secret `x` with the distribution `μ`, and returns it with the new distribution of `x`. -/
def look (μ : Measure X) (k : X → PMF β) : PMF (β × Measure X) := (mix μ k).map fun b => (b, posterior μ k b)

/-- **A held secret acts as one draw.** After a value of positive mass the secret has a probability distribution again. Between
two steps it may be joined with a further independent draw `y` and mapped. Then the two values have the joint masses that one
draw of `x` and `y` gives them. Taking later steps as one kernel `k'` extends this to any number of steps, which is not stated here. -/
def Looks : Prop := ∀ (X Y Z β γ : Type) [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [Inhabited β] [Inhabited γ]
  [Countable β] [Countable γ] (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (k : X → PMF β) (f : X × Y → Z) (k' : β → Z → PMF γ),
  (∀ b, Measurable fun x => k x b) → Measurable f → (∀ b c, Measurable fun z => k' b z c) →
  (∀ r ∈ (look μ k).support, IsProbabilityMeasure r.2) ∧
  ∀ b c, ((look μ k).bind fun r => (mix ((r.2.prod ν).map f) (k' r.1)).map (r.1, ·)) (b, c) =
    ∫⁻ p, k p.1 b * k' b (f p) c ∂μ.prod ν

end JointTest
