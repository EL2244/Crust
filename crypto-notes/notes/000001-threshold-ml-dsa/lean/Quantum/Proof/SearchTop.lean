import Quantum.Proof.HideTop
import Quantum.Proof.HideRulesSearch
import Quantum.Proof.SearchGame
import Quantum.Proof.Side
/-! # The rule Search for quantum adversaries, with no hypothesis -/
namespace Quantum
theorem searchRule : SearchRule :=
  Hiding.searchRule_of bridge bridgeCounts (Hiding.gameSearch_of sideMean Hiding.linearNear Hiding.gameHide)
end Quantum
