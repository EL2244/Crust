import Ml87.Glaze.Game.Seeded.Main
import Ml87.Glaze.Game.Argument.Main
/-! # Glaze at ML-DSA-87: the dealer's seeds -/
namespace Ml87.Glaze
open _root_.Glaze

theorem seeds : Game.Seeds := Game.seeds
theorem seededJoin : Game.SeededJoin := Game.seededJoin
theorem loads : Game.Loads := Game.loads
theorem seedFigure : Game.SeedFigure := Game.seedFigure
theorem Whole.seeded : Game.SeededToKeyOnly := Game.seededJoin Game.wholeToKeyOnly

end Ml87.Glaze
