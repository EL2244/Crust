import Ml87.Quantum.Proof.HideTop
import Ml87.Quantum.Proof.HideRulesSearch
import Quantum.Proof.SearchGame
import Quantum.Proof.Side
-- A copy of `Quantum.Proof.SearchTop` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The rule Search for quantum adversaries, with no hypothesis -/
namespace Quantum
theorem searchRule : SearchRule :=
  Hiding.searchRule_of bridge bridgeCounts (Hiding.gameSearch_of sideMean Hiding.linearNear Hiding.gameHide)
end Quantum
