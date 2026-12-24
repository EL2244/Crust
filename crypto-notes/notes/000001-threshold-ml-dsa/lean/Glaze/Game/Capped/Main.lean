import Glaze.Game.Proof.Capped.Ends
import Glaze.Game.Proof.Capped.Controls
import Glaze.Game.Proof.Line.TopCapped
/-! # Glaze with a cap on heavy draws: the theorems -/
namespace Glaze.Game.Capped.Main

theorem opens : Opens := Capped.opens
theorem costs : Costs := Capped.costs
theorem atMost : AtMost := Capped.atMost
theorem onForger : OnForger := Capped.onForger
theorem near : Near := Capped.near
theorem advantages : Advantages := Capped.advantages
theorem sameCalls : SameCalls := Capped.sameCalls
theorem figures : Figures := Capped.figures
theorem printed : Printed := Capped.printed
theorem secure : Secure := Capped.secure
theorem closesCapped : Line.ClosesCapped := Line.closesCapped
theorem bitsCapped : Line.BitsCapped := Line.bitsCapped
theorem met : Met := Capped.met
theorem sharp : Sharp := Capped.sharp

end Glaze.Game.Capped.Main
