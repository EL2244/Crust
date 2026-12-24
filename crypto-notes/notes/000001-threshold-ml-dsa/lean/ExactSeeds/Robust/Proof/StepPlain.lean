import ExactSeeds.Robust.Proof.StepPlainCalls
import ExactSeeds.Robust.Proof.StepPlainGo
import ExactSeeds.Robust.Proof.StepPlainItems
import ExactSeeds.Robust.Proof.Facts
import ExactSeeds.Robust.Proof.Sums
import ExactSeeds.Robust.Proof.StepPlainAccount
/-! The asks that send no message of a run. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine Setup

variable (X : Setup) (μ : X.G.Streams)
theorem step_hash (z) : StepAt X μ (.inl (.inr z)) := Outer.at_hash z
theorem step_fix (known key) : StepAt X μ (.inr (.fix known key)) := Outer.at_fix known key
theorem step_plain (x) : StepAt X μ (.inr (.plain x)) := Outer.at_plain x
theorem step_offer (y) : StepAt X μ (.inr (.offer y)) := Outer.at_offer y
theorem step_go (g) : StepAt X μ (.inr (.go g)) := Outer.at_go g
theorem step_verdict (i b ready points) : StepAt X μ (.inr (.verdict i b ready points)) := Outer.at_verdict i b ready points
theorem step_account (j l) : StepAt X μ (.inr (.account j l)) := Outer.at_account j l
theorem step_answer (l y) : StepAt X μ (.inr (.answer l y)) := Outer.at_answer l y
end ExactSeeds.Robust.Proof
