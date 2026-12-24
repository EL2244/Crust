import ExactSeeds.SlotRuns.Proof.StepPlainItems
import ExactSeeds.SlotRuns.Proof.StepPlainGo
/-! Calls of the oracle, and asks outside runs. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine Setup

variable (X : Setup) (μ : X.G.Streams)
theorem step_hash (z) : StepAt X μ (.inl (.inr z)) := Outer.at_hash z
theorem step_fix (known key) : StepAt X μ (.inr (.fix known key)) := Outer.at_fix known key
theorem step_plain (x) : StepAt X μ (.inr (.plain x)) := Outer.at_plain x
theorem step_offer (y) : StepAt X μ (.inr (.offer y)) := Outer.at_offer y
theorem step_go (g) : StepAt X μ (.inr (.go g)) := Outer.at_go g
theorem step_verdict (i b pass points) : StepAt X μ (.inr (.verdict i b pass points)) := Outer.at_verdict i b pass points
end ExactSeeds.SlotRuns.Proof
