import Quantum.Proof.HideCore
import Quantum.Proof.HideNames
import Quantum.Proof.HideTables
import Quantum.Proof.HideGame
import Ml87.Quantum.Proof.HideRulesBy
import Ml87.Quantum.Proof.HideRulesOn
import Quantum.Proof.BridgeTop
import Quantum.Proof.BaseMean
import Quantum.Proof.BaseTop
-- A copy of `Quantum.Proof.HideTop` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # One-way to hiding for quantum adversaries, with no hypothesis -/
namespace Quantum
theorem Hiding.gameHide : Hiding.GameHide := Hiding.Game.gameHide_of Hiding.core Hiding.names Hiding.tables formed
theorem hideBy : HideBy := Hiding.hideBy_of bridge bridgeCounts Hiding.gameHide Hiding.linearNear
theorem hideOn : HideOn := Hiding.hideOn_of Hiding.gameHide Hiding.linearNear
theorem hidePlayer : HidePlayer := Hiding.hidePlayer_of hideOn
theorem hideStems : HideStems := Hiding.hideStems_of hideOn
theorem flaggedHide : FlaggedHide := Hiding.sdRules_of hideOn
end Quantum
