import Glaze.Finer.Game.All.Main
import Glaze.Finer.Game.Heavy.Main
/-! # Glaze at ML-DSA-65 with cells of 11 bits: the layers and the figures, joined -/
namespace Glaze.Finer
open _root_.Glaze

theorem Whole.unforgeable : _root_.Glaze.Game.Unforgeable := _root_.Glaze.Game.Whole.unforgeable
theorem Whole.printed : _root_.Glaze.Game.Printed := _root_.Glaze.Game.Whole.printed
theorem Whole.printedSeeded : _root_.Glaze.Game.PrintedSeeded := _root_.Glaze.Game.Whole.printedSeeded
theorem Whole.onEngine : _root_.Glaze.Game.OnEngine.Secure := _root_.Glaze.Game.Whole.onEngine
theorem Whole.onWire : _root_.Glaze.Game.OnWire.Secure := _root_.Glaze.Game.Whole.onWire
theorem Heavy.withSampler : _root_.Glaze.Game.Heavy.WithSampler := _root_.Glaze.Game.Heavy.withSampler_of _root_.Glaze.Game.Whole.unforgeable _root_.Glaze.Game.Whole.printed
theorem Fixed.sampledUnforgeable : _root_.Glaze.Game.SampledUnforgeable := _root_.Glaze.Game.Fixed.Main.sampledUnforgeable
theorem Fixed.sampledPrinted : _root_.Glaze.Game.SampledPrinted := _root_.Glaze.Game.Fixed.Main.sampledPrinted
theorem Fixed.codePrinted : _root_.Glaze.Game.CodePrinted := _root_.Glaze.Game.Fixed.Main.codePrinted
theorem All.secure : _root_.Glaze.Game.All.Secure := _root_.Glaze.Game.All.Main.secure
theorem All.printed : _root_.Glaze.Game.All.Printed := _root_.Glaze.Game.All.Main.printed

end Glaze.Finer
