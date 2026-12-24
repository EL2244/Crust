import Glaze.Finer.Game.Proof.Pool.Most
import Glaze.Finer.Game.Proof.Pool.Unready
import Glaze.Finer.Game.Main
-- A copy of a part of `Glaze.Game.Pool.Main` for cells of 11 bits and more signers.
/-! # Glaze with its pool: the theorems -/
namespace Glaze.Game

theorem realizes : Realizes := Hybrid.realizes_of_unready Hybrid.unready
theorem poolToKeyOnly : PoolToKeyOnly := Hybrid.poolToKeyOnly_of realizes toKeyOnly
theorem poolForgerCounts : PoolForgerCounts := Hybrid.poolForgerCounts_of realizes forgerCounts

end Glaze.Game
