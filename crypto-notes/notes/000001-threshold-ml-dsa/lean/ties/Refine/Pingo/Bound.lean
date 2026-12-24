import Refine.Pingo.Proof.Bound
import Refine.Pingo.Proof.BoundWhole
import Refine.Pingo.Proof.LateSteps
import Refine.Pingo.Proof.BoundChain
/-! # The tops on the bound forms -/
namespace Refine.Pingo
theorem boundSession : Bound.Refines := Bound.refines
theorem boundRules : Bound.Rules ∧ Bound.Chained := ⟨Bound.rules, Bound.chained⟩
theorem boundKeying : BoundKeys.Keying := ⟨BoundKeys.loads, BoundKeys.generates⟩
theorem boundComposed : BoundKeys.Composes := BoundKeys.composes
theorem lateParts : Late.Parts := ⟨Late.radii, Late.veils, Late.tables, Late.relates, Late.weighs⟩
theorem lateSession : Late.Refines := Late.refines
theorem lateRules : Late.Rules ∧ Late.Once := ⟨Late.rules, Late.once⟩
theorem lateDraws : Late.Joined := Late.joined
theorem boundMeets : Meeting ∧ Forms := ⟨meeting, forms⟩
end Refine.Pingo
