import Quantum.Proof.ChainTop
import Quantum.Witness.Chain
import Quantum.Witness.CollideMore
import Quantum.Witness.ChainGrover
/-! # The three rules with their witnesses and controls -/
namespace Quantum
theorem chain_all : (CollideRule ∧ HashChainRule ∧ ClosedChainRule ∧ CollideUnder ∧ HashChainUnder ∧ ClosedChainUnder) ∧
    (CollideWit.Witness ∧ CollideWit.Control ∧ CollideWit.NeedsRoot ∧ CollideWit.NeedsLayer) ∧ (ChainWit.Picks ∧ ChainWit.NeedsClosed ∧ ChainWit.Follows) ∧
    ChainGrover.Gain :=
  ⟨chain_rules, ⟨CollideWit.witness, CollideWit.control, CollideWit.needsRoot, CollideWit.needsLayer⟩, ChainWit.witnesses, ChainGrover.gain⟩
end Quantum
