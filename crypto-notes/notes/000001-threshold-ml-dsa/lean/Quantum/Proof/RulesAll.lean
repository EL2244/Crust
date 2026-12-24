import Quantum.Proof.CoreTop
import Quantum.Proof.HideTop
import Quantum.Proof.SearchTop
import Quantum.Proof.ReprogramAll
import Quantum.Proof.RangeTop
import Quantum.Witness.Range
import Quantum.Proof.ChainAll
import Quantum.Witness.HideRelay
import Quantum.Proof.SquaredTop
/-! # The model of quantum adversaries and the rules on oracles, in one place -/
namespace Quantum
theorem rules : HideBy ∧ HideOn ∧ SearchRule ∧ ReprogramRule ∧ ReprogramManyRule ∧ SmallRangeRule ∧ CollideRule ∧ HashChainRule ∧ ClosedChainRule ∧
    SquaredRule :=
  ⟨hideBy, hideOn, searchRule, reprogramRule, reprogramManyRule, smallRangeRule, chain_rules.1, chain_rules.2.1, chain_rules.2.2.1, squaredRule⟩
end Quantum
