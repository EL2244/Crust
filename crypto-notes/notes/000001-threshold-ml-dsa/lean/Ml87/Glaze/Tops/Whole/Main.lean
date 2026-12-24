import Ml87.Glaze.Game.All.Main
import Ml87.Glaze.Game.Heavy.Main
/-! # Glaze at ML-DSA-87: the layers and the figures, joined -/
namespace Ml87.Glaze
open _root_.Glaze

theorem Whole.unforgeable : Game.Unforgeable := Game.Whole.unforgeable
theorem Whole.printed : Game.Printed := Game.Whole.printed
theorem Whole.printedSeeded : Game.PrintedSeeded := Game.Whole.printedSeeded
theorem Whole.onEngine : Game.OnEngine.Secure := Game.Whole.onEngine
theorem Whole.onWire : Game.OnWire.Secure := Game.Whole.onWire
theorem Heavy.withSampler : Game.Heavy.WithSampler := Game.Heavy.withSampler_of Game.Whole.unforgeable Game.Whole.printed
theorem Fixed.sampledUnforgeable : Game.SampledUnforgeable := Game.Fixed.Main.sampledUnforgeable
theorem Fixed.sampledPrinted : Game.SampledPrinted := Game.Fixed.Main.sampledPrinted
theorem Fixed.codePrinted : Game.CodePrinted := Game.Fixed.Main.codePrinted
theorem All.secure : Game.All.Secure := Game.All.Main.secure
theorem All.printed : Game.All.Printed := Game.All.Main.printed

end Ml87.Glaze
