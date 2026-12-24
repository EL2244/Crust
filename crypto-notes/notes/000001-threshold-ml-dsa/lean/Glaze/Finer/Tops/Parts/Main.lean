import Glaze.Finer.Game.Parts.Main
import Glaze.Finer.Game.Witness.Parts
import MoulinUnaided.Proof.EngineWire.Pads
import MoulinUnaided.Proof.EngineWire.PartsTable
/-! # Glaze at ML-DSA-65: oracles that are called part by part -/
namespace Glaze.Finer
open _root_.Glaze

theorem Parts.engineAlike : _root_.Glaze.Game.OnParts.ActAlike := _root_.Glaze.Game.OnParts.Main.engineAlike
theorem Parts.toIdealCoins : _root_.Glaze.Game.OnParts.ToCoins := _root_.Glaze.Game.OnParts.Main.toIdealCoins
theorem Parts.realPad : _root_.Glaze.Game.OnParts.RealPads := _root_.Glaze.Game.OnParts.Main.realPad
theorem Parts.oneDraw : _root_.Glaze.Game.OnParts.OneDraw := _root_.Glaze.Game.OnParts.Main.oneDraw
theorem Parts.wholeTossHeavy : _root_.Glaze.Game.OnParts.WholeIsHeavy := _root_.Glaze.Game.OnParts.Main.wholeTossHeavy
theorem Parts.sameAsWhole : _root_.Glaze.Game.OnParts.SameGame := _root_.Glaze.Game.OnParts.Main.sameAsWhole
theorem Parts.partsFair : _root_.Glaze.Game.OnParts.CutsFair := _root_.Glaze.Game.OnParts.Main.partsFair
theorem Parts.reductionsAlike : _root_.Glaze.Game.OnParts.DirectAlike := _root_.Glaze.Game.OnParts.Main.reductionsAlike
theorem Parts.forgerAlike : _root_.Glaze.Game.OnParts.SolverAlike := _root_.Glaze.Game.OnParts.Main.forgerAlike
theorem Parts.wholeTwistHeavy : _root_.Glaze.Game.OnParts.TwistIsHeavy := _root_.Glaze.Game.OnParts.Main.wholeTwistHeavy
theorem Parts.around : _root_.Glaze.Game.OnParts.Around := _root_.Glaze.Game.OnParts.Main.around
theorem Parts.secure : _root_.Glaze.Game.OnParts.Secure := _root_.Glaze.Game.OnParts.Main.secure
theorem Parts.closedAll : _root_.Glaze.Game.OnParts.ClosedAll := _root_.Glaze.Game.OnParts.Main.closedAll
theorem Parts.closedPrinted : _root_.Glaze.Game.OnParts.ClosedPrinted := _root_.Glaze.Game.OnParts.Main.closedPrinted
theorem Parts.closedCode : _root_.Glaze.Game.OnParts.ClosedCode := _root_.Glaze.Game.OnParts.Main.closedCode
theorem Parts.inNumbers : _root_.Glaze.Game.OnParts.InNumbers := _root_.Glaze.Game.OnParts.Main.inNumbers
theorem Parts.fewDraws : _root_.Glaze.Game.OnParts.FewDraws := _root_.Glaze.Game.OnParts.Main.fewDraws
theorem Parts.wholeStreamsHeavy : _root_.Glaze.Game.OnParts.WholesAreHeavy := _root_.Glaze.Game.OnParts.Main.wholeStreamsHeavy
theorem Parts.signs : _root_.Glaze.Game.OnParts.Witness.Signs := _root_.Glaze.Game.OnParts.Witness.signs
theorem Parts.noDeal : _root_.Glaze.Game.OnParts.Witness.NoDeal := _root_.Glaze.Game.OnParts.Witness.noDeal

end Glaze.Finer
