import Glaze.Finer.Game.Integer.Main
/-! # Glaze at ML-DSA-65 with cells of 11 bits: the ends at MLWE with an integer secret -/
namespace Glaze.Finer
open _root_.Glaze

theorem Integer.link : _root_.Glaze.Game.IntegerLink := _root_.Glaze.Game.Integer.Main.link
theorem Integer.ends : _root_.Glaze.Game.EndsAtIntegers := _root_.Glaze.Game.Integer.Main.ends
theorem Integer.printed : _root_.Glaze.Game.PrintedInteger := _root_.Glaze.Game.Integer.Main.printed
theorem Integer.closed : _root_.Glaze.Game.ClosedInteger := _root_.Glaze.Game.Integer.Main.closed
theorem Integer.keysEnd : _root_.Glaze.Game.Generated.KeysEndAtIntegers := _root_.Glaze.Game.Integer.Main.keysEnd
theorem Integer.unforged : _root_.Glaze.Game.Generated.UnforgedInteger := _root_.Glaze.Game.Integer.Main.unforged
theorem Integer.closedKeys : _root_.Glaze.Game.Generated.ClosedKeysInteger := _root_.Glaze.Game.Integer.Main.closedKeys
theorem Integer.closedEngine : _root_.Glaze.Game.Generated.ClosedEngineInteger := _root_.Glaze.Game.Integer.Main.closedEngine

end Glaze.Finer
