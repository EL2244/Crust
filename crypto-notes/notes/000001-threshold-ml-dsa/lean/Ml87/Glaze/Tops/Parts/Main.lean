import Ml87.Glaze.Game.Parts.Main
import Ml87.Glaze.Game.Witness.Parts
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.Pads
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.PartsTable
/-! # Glaze at ML-DSA-87: oracles that are called part by part -/
namespace Ml87.Glaze
open _root_.Glaze

theorem Parts.engineAlike : Game.OnParts.ActAlike := Game.OnParts.Main.engineAlike
theorem Parts.toIdealCoins : Game.OnParts.ToCoins := Game.OnParts.Main.toIdealCoins
theorem Parts.realPad : Game.OnParts.RealPads := Game.OnParts.Main.realPad
theorem Parts.padLaid : _root_.MoulinUnaided.EngineWire.Laid := _root_.MoulinUnaided.EngineWire.laid
theorem Parts.padsCancel : _root_.MoulinUnaided.EngineWire.Cancels := _root_.MoulinUnaided.EngineWire.cancels
theorem Parts.fewPads : _root_.MoulinUnaided.EngineWire.FewPads := _root_.MoulinUnaided.EngineWire.fewPads
theorem Parts.tablesByParts : _root_.MoulinUnaided.EngineWire.Parts.Claim := _root_.MoulinUnaided.EngineWire.Parts.claim
theorem Parts.oneDraw : Game.OnParts.OneDraw := Game.OnParts.Main.oneDraw
theorem Parts.wholeTossHeavy : Game.OnParts.WholeIsHeavy := Game.OnParts.Main.wholeTossHeavy
theorem Parts.sameAsWhole : Game.OnParts.SameGame := Game.OnParts.Main.sameAsWhole
theorem Parts.partsFair : Game.OnParts.CutsFair := Game.OnParts.Main.partsFair
theorem Parts.reductionsAlike : Game.OnParts.DirectAlike := Game.OnParts.Main.reductionsAlike
theorem Parts.forgerAlike : Game.OnParts.SolverAlike := Game.OnParts.Main.forgerAlike
theorem Parts.wholeTwistHeavy : Game.OnParts.TwistIsHeavy := Game.OnParts.Main.wholeTwistHeavy
theorem Parts.around : Game.OnParts.Around := Game.OnParts.Main.around
theorem Parts.secure : Game.OnParts.Secure := Game.OnParts.Main.secure
theorem Parts.closedAll : Game.OnParts.ClosedAll := Game.OnParts.Main.closedAll
theorem Parts.closedPrinted : Game.OnParts.ClosedPrinted := Game.OnParts.Main.closedPrinted
theorem Parts.closedCode : Game.OnParts.ClosedCode := Game.OnParts.Main.closedCode
theorem Parts.inNumbers : Game.OnParts.InNumbers := Game.OnParts.Main.inNumbers
theorem Parts.fewDraws : Game.OnParts.FewDraws := Game.OnParts.Main.fewDraws
theorem Parts.wholeStreamsHeavy : Game.OnParts.WholesAreHeavy := Game.OnParts.Main.wholeStreamsHeavy
theorem Parts.signs : Game.OnParts.Witness.Signs := Game.OnParts.Witness.signs
theorem Parts.noDeal : Game.OnParts.Witness.NoDeal := Game.OnParts.Witness.noDeal

end Ml87.Glaze
