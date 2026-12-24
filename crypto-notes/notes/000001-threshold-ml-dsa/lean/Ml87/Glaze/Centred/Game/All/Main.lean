import Ml87.Glaze.Centred.Game.Fixed.Joined.Main
import Ml87.Glaze.Centred.Game.Proof.Engine.All
-- A copy of `Glaze.Centred.Game.All.Main` at the constants of ML-DSA-87.
/-! # Glaze on the engine, with seeds and samplers: the theorems -/
namespace Glaze.Game.All.Main

theorem seedsBesideDraws : Seeds := seeds
theorem around : Around := around_of OnEngine.Main.wireToIdealCoins Fixed.Main.sampled
theorem secure : Secure := secure_of around Whole.unforgeable Whole.printed

end Glaze.Game.All.Main
