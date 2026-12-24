import Glaze.Finer.Game.Proof.Seeded.Top
import Glaze.Finer.Game.Proof.Seeded.Loads
-- A copy of `Glaze.Game.Seeded.Main` for cells of 11 bits and more signers.
/-! # Glaze with a dealer that reads its draws from seeds: the theorems -/
namespace Glaze.Game

theorem seeds : Seeds := Seeding.seeds
theorem seededJoin : SeededJoin := Seeding.seededToKeyOnly_of
theorem loads : Loads := Seeding.loads
theorem seedFigure : SeedFigure := Seeding.seedFigure

end Glaze.Game
