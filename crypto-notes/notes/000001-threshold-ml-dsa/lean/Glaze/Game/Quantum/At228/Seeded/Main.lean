import Glaze.Game.Quantum.At228.Proof.Seeded.Top
import Glaze.Game.Proof.Seeded.Loads
import Glaze.Game.Quantum.At228.Statement.Seeded
import Glaze.Game.Seeded.Main
/-! # Glaze with a dealer that reads its draws from seeds: the theorems -/
namespace Glaze.Game.At228

theorem seedsClassical : Seeds := Seeding.seeds
theorem seededJoin : SeededJoin := Seeding.seededToKeyOnly_of

end Glaze.Game.At228
