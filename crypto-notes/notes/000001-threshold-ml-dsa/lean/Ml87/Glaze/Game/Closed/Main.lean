import Ml87.Glaze.Game.Proof.ClosedFactor
-- A copy of `Glaze.Game.Closed.Main` at the constants of ML-DSA-87.
/-! # Glaze with a named dealer and a written sampler: the theorems -/
namespace Glaze.Game.Closed.Main

theorem overCoins : Closed := closed
theorem allParts : ClosedAll := closedAll
theorem allPrinted : ClosedPrinted := closedPrinted
theorem factorOverCoins : FactorOverCoins := factorOverCoins_of closed gridCost
theorem factorPrinted : FactorPrinted := factorPrinted_of closedPrinted gridCost

end Glaze.Game.Closed.Main
