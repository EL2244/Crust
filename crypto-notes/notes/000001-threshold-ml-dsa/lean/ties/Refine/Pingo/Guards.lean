import Refine.Pingo.Proof.Guards
/-! # The top on the tests of the bound forms -/
namespace Refine.Pingo
theorem boundGuards : Bound.Guards ∧ Bound.Veiled ∧ Bound.Salted := ⟨Bound.guards, Bound.veiled, Bound.salted⟩
end Refine.Pingo
