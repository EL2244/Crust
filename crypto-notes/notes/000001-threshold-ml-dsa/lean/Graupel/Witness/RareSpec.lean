import Graupel.Statement.Liveness
import Graupel.Witness.CorrectSpec
/-! # Graupel: the hypothesis on the evaluator gives no rate of signing

These controls mark the limit of the witnesses. The hypothesis can be met by evaluators that almost never pass a block,
and the example behind Delivered is one of them (Graupel.Live.example_rare). A rate needs the second hypothesis of
`Graupel/Statement/Delivery/Claim`. -/
noncomputable section
namespace Graupel.Live
open Common Graupel.Control

/-- The evaluator passes a block only if the seed ρ of A is 0. -/
def OnlyAtZero (E : Evaluator) : Prop := ∀ T α, E.passes (E.eval T α) → T.ρ = 0
/-- Such an evaluator meets the hypothesis at 2 ^ (-256), whatever its ciphertexts hold. -/
def AnyMeets : Prop := ∀ E : Evaluator, OnlyAtZero E → E.Correct (2 ^ (-256 : ℝ))
/-- Its luck is at most 2 ^ (-256), so Delivers promises nothing for it. -/
def NoLuck : Prop := Honestly fun E F T N C t I msg => OnlyAtZero E → luck F T N C t I msg ≤ 2 ^ (-256 : ℝ)
/-- The figure of the circuit is met by an evaluator that passes exactly one value of the streams on each table. -/
def OneBlock : Prop := ∃ E : Evaluator, E.Correct (2 ^ (-130.91 : ℝ)) ∧ ∀ T, ∃! α, E.passes (E.eval T α)
def Rare : Prop := AnyMeets ∧ NoLuck ∧ OneBlock
end Graupel.Live
