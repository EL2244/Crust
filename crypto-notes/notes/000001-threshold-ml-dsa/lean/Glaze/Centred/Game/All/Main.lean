import Glaze.Centred.Game.Fixed.Joined.Main
import Glaze.Centred.Game.Proof.Engine.All
-- A copy of `Glaze.Game.All.Main` for lists of rows, files and three widths.
/-! # Glaze on the engine, with seeds and samplers: the theorems -/
namespace Glaze.Game.All.Main

theorem seedsBesideDraws : Seeds := seeds
theorem around : Around := around_of OnEngine.Main.wireToIdealCoins Fixed.Main.sampled
theorem secure : Secure := secure_of around Whole.unforgeable Whole.printed

end Glaze.Game.All.Main
