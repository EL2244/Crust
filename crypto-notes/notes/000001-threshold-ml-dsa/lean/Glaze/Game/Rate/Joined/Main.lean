import Glaze.Game.Rate.Proof.Joined
import Glaze.Game.Rate.Main
import Glaze.Game.Whole.Main
/-! # Glaze: the bound in print with a number for `R` -/
namespace Glaze.Game

theorem printedAtRate : PrintedAtRate := Rate.printedAtRate_of Whole.printed rateKept
theorem printedAtOwnRate : PrintedAtOwnRate := Rate.printedAtOwnRate_of Whole.printed ratePrinted

end Glaze.Game
