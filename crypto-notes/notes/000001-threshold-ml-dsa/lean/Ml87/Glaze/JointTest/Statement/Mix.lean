import Ml87.Common.Dist
-- A copy of `JointTest.Statement.Mix`, cut to what is used here, with no constant changed.
/-! # A discrete value that is computed from a real draw

A program of a game draws from distributions on countable types only. `mix` gives the distribution of a discrete value whose
own distribution depends on a hidden real draw. -/
noncomputable section
namespace JointTest
open MeasureTheory

open Classical in
/-- Draw `x` from `μ`, then a value from `k x`, and forget `x`. The value `b` has the mean of `k x b` as its mass. The second case
does not occur for a probability `μ`, a measurable `k` and a countable type of values (`Mixes`). -/
def mix {X β : Type} [MeasurableSpace X] [Inhabited β] (μ : Measure X) (k : X → PMF β) : PMF β :=
  if h : HasSum (fun b => ∫⁻ x, k x b ∂μ) 1 then ⟨_, h⟩ else pure default

/-- **The masses of a mixture.** -/
def Mixes : Prop := ∀ (X β : Type) [MeasurableSpace X] [Inhabited β] [Countable β] (μ : Measure X) [IsProbabilityMeasure μ]
  (k : X → PMF β), (∀ b, Measurable fun x => k x b) → ∀ b, mix μ k b = ∫⁻ x, k x b ∂μ

end JointTest
