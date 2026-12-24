import Glaze.Game.Proof.Closed
/-! # Glaze with a named dealer and a written sampler: the theorems -/
namespace Glaze.Game.Closed.Main

theorem overCoins : Closed := closed
theorem continuousEnd : ClosedContinuous := closedContinuous
theorem allParts : ClosedAll := closedAll
theorem allPrinted : ClosedPrinted := closedPrinted

end Glaze.Game.Closed.Main
