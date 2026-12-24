import Refine.Glaze.Proof.RimeKeys
import Glaze.Game.RimeKeys.Main
/-! # The key check in integers under Rime's key generation: the theorems -/
namespace Refine.Glaze.RimeKeys.Main

theorem numbered : Numbered := RimeKeys.numbered
theorem computes : Computes := RimeKeys.computes
theorem serves : Serves := RimeKeys.serves
theorem closed : Closed := closed_of Glaze.Game.RimeKeys.Main.unforged

end Refine.Glaze.RimeKeys.Main
