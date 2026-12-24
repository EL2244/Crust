import Ml87.Glaze.Centred.Game.Proof.Seeded.Top
import Ml87.Glaze.Centred.Game.Proof.Seeded.Loads
-- A copy of `Glaze.Centred.Game.Seeded.Main` at the constants of ML-DSA-87.
/-! # Glaze with a dealer that reads its draws from seeds: the theorems -/
namespace Glaze.Game

theorem seeds : Seeds := Seeding.seeds
theorem seededJoin : SeededJoin := Seeding.seededToKeyOnly_of
theorem loads : Loads := Seeding.loads
theorem seedFigure : SeedFigure := Seeding.seedFigure

end Glaze.Game
