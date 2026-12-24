import Glaze.Finer.Game.Fixed.Joined.Main
import Glaze.Finer.Game.Proof.Engine.All
-- A copy of `Glaze.Game.All.Main` for cells of 11 bits and more signers.
/-! # Glaze on the engine, with seeds and samplers: the theorems -/
namespace Glaze.Game.All.Main

theorem seedsBesideDraws : Seeds := seeds
theorem around : Around := around_of OnEngine.Main.wireToIdealCoins Fixed.Main.sampled
theorem secure : Secure := secure_of around Whole.unforgeable Whole.printed
theorem printed : Printed := printed_of OnEngine.Main.wireToIdealCoins Fixed.Main.sampledPrinted
theorem smallTerms : Figure := figure

end Glaze.Game.All.Main
