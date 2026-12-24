import Ml87.Glaze.Centred.Game.Seeded.Main
import Ml87.Glaze.Centred.Game.Argument.Main
-- A copy of `Glaze.Centred.Tops.Seeded.Main` at the constants of ML-DSA-87.
/-! # Glaze at ML-DSA-87 with the centred row: the dealer's seeds -/
namespace Ml87.Glaze.Centred
open _root_.Glaze

theorem seeds : _root_.Glaze.Game.Seeds := _root_.Glaze.Game.seeds
theorem seededJoin : _root_.Glaze.Game.SeededJoin := _root_.Glaze.Game.seededJoin
theorem loads : _root_.Glaze.Game.Loads := _root_.Glaze.Game.loads
theorem seedFigure : _root_.Glaze.Game.SeedFigure := _root_.Glaze.Game.seedFigure
theorem Whole.seeded : _root_.Glaze.Game.SeededToKeyOnly := _root_.Glaze.Game.seededJoin _root_.Glaze.Game.wholeToKeyOnly

end Ml87.Glaze.Centred
