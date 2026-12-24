import Ml87.Glaze.Centred.Game.All.Main
import Ml87.Glaze.Centred.Game.Heavy.Main
-- A copy of `Glaze.Centred.Tops.Whole.Main` at the constants of ML-DSA-87.
/-! # Glaze at ML-DSA-87 with the centred row: the layers and the figures, joined -/
namespace Ml87.Glaze.Centred
open _root_.Glaze

theorem Whole.unforgeable : _root_.Glaze.Game.Unforgeable := _root_.Glaze.Game.Whole.unforgeable
theorem Whole.printed : _root_.Glaze.Game.Printed := _root_.Glaze.Game.Whole.printed
theorem Whole.printedSeeded : _root_.Glaze.Game.PrintedSeeded := _root_.Glaze.Game.Whole.printedSeeded
theorem Whole.onEngine : _root_.Glaze.Game.OnEngine.Secure := _root_.Glaze.Game.Whole.onEngine
theorem Whole.onWire : _root_.Glaze.Game.OnWire.Secure := _root_.Glaze.Game.Whole.onWire
theorem Heavy.withSampler : _root_.Glaze.Game.Heavy.WithSampler := _root_.Glaze.Game.Heavy.withSampler_of _root_.Glaze.Game.Whole.unforgeable _root_.Glaze.Game.Whole.printed
theorem Fixed.sampledUnforgeable : _root_.Glaze.Game.SampledUnforgeable := _root_.Glaze.Game.Fixed.Main.sampledUnforgeable
theorem All.secure : _root_.Glaze.Game.All.Secure := _root_.Glaze.Game.All.Main.secure

end Ml87.Glaze.Centred
