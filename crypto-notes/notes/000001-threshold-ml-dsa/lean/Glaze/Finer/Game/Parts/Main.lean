import Glaze.Finer.Game.Proof.Parts.Join
import Glaze.Finer.Game.Proof.Parts.Thrifty
-- A copy of `Glaze.Game.Parts.Main` for cells of 11 bits and more signers.
/-! # Glaze with oracles that are called part by part: the theorems -/
namespace Glaze.Game.OnParts.Main

theorem engineAlike : ActAlike := actAlike
theorem toIdealCoins : ToCoins := wire
theorem realPad : RealPads := realPads
theorem oneDraw : OneDraw := OnParts.oneDraw
theorem wholeTossHeavy : WholeIsHeavy := wholeIsHeavy
theorem sameAsWhole : SameGame := sameGame
theorem partsFair : CutsFair := cutsFair
theorem reductionsAlike : DirectAlike := directAlike
theorem forgerAlike : SolverAlike := solverAlike
theorem around : Around := OnParts.around
theorem secure : Secure := OnParts.secure
theorem closedAll : ClosedAll := OnParts.closedAll
theorem closedPrinted : ClosedPrinted := OnParts.closedPrinted
theorem closedCode : ClosedCode := OnParts.closedCode
theorem inNumbers : InNumbers := OnParts.inNumbers
theorem fewDraws : FewDraws := OnParts.fewDraws
theorem wholeTwistHeavy : TwistIsHeavy := twistIsHeavy
theorem wholeStreamsHeavy : WholesAreHeavy := wholesAreHeavy

end Glaze.Game.OnParts.Main
