import Glaze.Game.Proof.Seeded.Top
import Glaze.Game.Proof.Seeded.Loads
/-! # Glaze with a dealer that reads its draws from seeds: the theorems -/
namespace Glaze.Game

theorem seeds : Seeds := Seeding.seeds
theorem seededJoin : SeededJoin := Seeding.seededToKeyOnly_of
theorem loads : Loads := Seeding.loads
theorem seedFigure : SeedFigure := Seeding.seedFigure

end Glaze.Game
