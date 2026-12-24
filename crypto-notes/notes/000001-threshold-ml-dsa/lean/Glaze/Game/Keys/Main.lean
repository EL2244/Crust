import Glaze.Game.Proof.Keys.Top
import Glaze.Game.Proof.Keys.Hides
import Glaze.Game.Proof.Keys.Kept
import Glaze.Game.Proof.Keys.Carry
/-! # Glaze with the engine's matrices, channel keys, pads and names from the key: the theorems -/
namespace Glaze.Game.OnKeys.Main

theorem padsCancel : Cancels := cancels
theorem toIdealCoins : ToCoins := toCoins
theorem kept : Kept := kept_of hides_seeded hides_streamed
theorem around : Around := OnKeys.around toCoins kept
theorem secure : Secure := OnKeys.secure toCoins kept
theorem closedAll : ClosedAll := OnKeys.closedAll toCoins kept
theorem closedPrinted : ClosedPrinted := OnKeys.closedPrinted toCoins kept
theorem closedCode : ClosedCode := OnKeys.closedCode toCoins kept
theorem inNumbers : InNumbers := OnKeys.inNumbers toCoins kept

end Glaze.Game.OnKeys.Main
