import Ml87.Glaze.Game.Fixed.Series
import Ml87.Glaze.Game.Whole.Main
-- A part of `Glaze.Game.Fixed.Main` and `Series` at the constants of ML-DSA-87.
/-! # Glaze with samplers in fixed point: the joined bounds -/
namespace Glaze.Game.Fixed.Main

theorem sampledUnforgeable : SampledUnforgeable := sampledUnforgeable_of sampled Whole.unforgeable
theorem sampledPrinted : SampledPrinted := sampledPrinted_of sampled Whole.printed
theorem codePrinted : CodePrinted := codePrinted_of sampledPrinted codeMeets

end Glaze.Game.Fixed.Main
