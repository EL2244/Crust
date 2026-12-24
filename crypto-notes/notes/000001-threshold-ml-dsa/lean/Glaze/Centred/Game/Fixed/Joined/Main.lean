import Glaze.Centred.Game.Fixed.Series
import Glaze.Centred.Game.Whole.Main
-- A copy of `Glaze.Finer.Game.Fixed.Joined.Main` for lists of rows, files and three widths.
-- A part of `Glaze.Game.Fixed.Main` and `Series` at the constants of ML-DSA-65.
/-! # Glaze with samplers in fixed point: the joined bounds -/
namespace Glaze.Game.Fixed.Main

theorem sampledUnforgeable : SampledUnforgeable := sampledUnforgeable_of sampled Whole.unforgeable

end Glaze.Game.Fixed.Main
