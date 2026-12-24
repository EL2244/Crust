import Glaze.Centred.Game.Seeded.Main
import Glaze.Centred.Game.Argument.Main
-- A copy of `Glaze.Finer.Tops.Seeded.Main` for lists of rows, files and three widths.
/-! # Glaze at ML-DSA-65 with the centred row: the dealer's seeds -/
namespace Glaze.Centred
open _root_.Glaze

theorem seeds : _root_.Glaze.Game.Seeds := _root_.Glaze.Game.seeds
theorem seededJoin : _root_.Glaze.Game.SeededJoin := _root_.Glaze.Game.seededJoin
theorem loads : _root_.Glaze.Game.Loads := _root_.Glaze.Game.loads
theorem seedFigure : _root_.Glaze.Game.SeedFigure := _root_.Glaze.Game.seedFigure
theorem Whole.seeded : _root_.Glaze.Game.SeededToKeyOnly := _root_.Glaze.Game.seededJoin _root_.Glaze.Game.wholeToKeyOnly

end Glaze.Centred
