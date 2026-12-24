import Ml87.Glaze.Centred.Game.Fixed.Series
import Ml87.Glaze.Centred.Game.Whole.Main
-- A copy of `Glaze.Centred.Game.Fixed.Joined.Main` at the constants of ML-DSA-87.
-- A part of `Glaze.Game.Fixed.Main` and `Series` at the constants of ML-DSA-87.
/-! # Glaze with samplers in fixed point: the joined bounds -/
namespace Glaze.Game.Fixed.Main

theorem sampledUnforgeable : SampledUnforgeable := sampledUnforgeable_of sampled Whole.unforgeable

end Glaze.Game.Fixed.Main
