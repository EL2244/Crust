import Quantum.Proof.WalkCollideRule
import Quantum.Proof.WalkChainRule
import Quantum.Proof.ChainUnder
/-! # The rules Collide, HashChain and HashChain with a closed part hold for quantum adversaries -/
namespace Quantum
theorem chain_rules : CollideRule ∧ HashChainRule ∧ ClosedChainRule ∧ CollideUnder ∧ HashChainUnder ∧ ClosedChainUnder :=
  ⟨Common.Walk.collideRule, Common.Walk.linkRule, Common.Walk.closedRule, Common.Walk.collideUnder, Common.Walk.linkUnder,
    Common.Walk.closedUnder⟩
end Quantum
