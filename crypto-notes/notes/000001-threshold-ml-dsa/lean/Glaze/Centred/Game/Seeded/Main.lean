import Glaze.Centred.Game.Proof.Seeded.Top
import Glaze.Centred.Game.Proof.Seeded.Loads
-- A copy of `Glaze.Game.Seeded.Main` for lists of rows, files and three widths.
/-! # Glaze with a dealer that reads its draws from seeds: the theorems -/
namespace Glaze.Game

theorem seeds : Seeds := Seeding.seeds
theorem seededJoin : SeededJoin := Seeding.seededToKeyOnly_of
theorem loads : Loads := Seeding.loads
theorem seedFigure : SeedFigure := Seeding.seedFigure

end Glaze.Game
