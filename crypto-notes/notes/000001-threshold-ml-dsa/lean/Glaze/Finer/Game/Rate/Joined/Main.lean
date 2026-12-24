import Glaze.Finer.Game.Rate.Proof.Joined
import Glaze.Finer.Game.Rate.Main
import Glaze.Finer.Game.Whole.Main
-- A copy of `Glaze.Game.Rate.Joined.Main` for cells of 11 bits and more signers.
/-! # Glaze: the bound in print with a number for `R` -/
namespace Glaze.Game

theorem printedAtRate : PrintedAtRate := Rate.printedAtRate_of Whole.printed rateKept

end Glaze.Game
