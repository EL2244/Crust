import Glaze.Game.Quantum.At228.Fixed.Main
import Glaze.Game.Quantum.At228.Proof.Engine.All
/-! # Glaze on the engine, with seeds and samplers: the theorems -/
namespace Glaze.Game.At228.All.Main

theorem seedsBesideDraws : Seeds := seeds
theorem around : Around := around_of OnEngine.Main.wireToIdealCoins Fixed.Main.sampled
theorem secure : Secure := secure_of around Whole.unforgeable Whole.printed
theorem printed : Printed := printed_of OnEngine.Main.wireToIdealCoins Fixed.Main.sampledPrinted
theorem continuous : Continuous := continuous_of around Whole.printedContinuous
theorem smallTerms : Figure := figure

end Glaze.Game.At228.All.Main
