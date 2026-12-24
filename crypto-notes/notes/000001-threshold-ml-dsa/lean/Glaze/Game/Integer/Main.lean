import Glaze.Game.Proof.Integer
import Glaze.Game.Proof.IntegerKeys
/-! # Glaze: the end at MLWE with an integer secret -/
namespace Glaze.Game.Integer.Main

theorem link : IntegerLink := Integer.link
theorem ends : EndsAtIntegers := Integer.ends
theorem printed : PrintedInteger := Integer.printed
theorem closed : ClosedInteger := Integer.closed
theorem keysEnd : Generated.KeysEndAtIntegers := Integer.keysEnd
theorem unforged : Generated.UnforgedInteger := Integer.unforged
theorem closedKeys : Generated.ClosedKeysInteger := Integer.closedKeys
theorem closedEngine : Generated.ClosedEngineInteger := Integer.closedEngine

end Glaze.Game.Integer.Main
