import Ml87.Glaze.Game.Rate.Proof.Joined
import Ml87.Glaze.Game.Rate.Main
import Ml87.Glaze.Game.Whole.Main
-- A copy of `Glaze.Game.Rate.Joined.Main` at the constants of ML-DSA-87.
/-! # Glaze: the bound in print with a number for `R` -/
namespace Glaze.Game

theorem printedAtRate : PrintedAtRate := Rate.printedAtRate_of Whole.printed rateKept

end Glaze.Game
