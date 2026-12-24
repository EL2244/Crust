import Glaze.Game.Proof.Pool.Most
import Glaze.Game.Proof.Pool.Unready
import Glaze.Game.Main
/-! # Glaze with its pool: the theorems -/
namespace Glaze.Game

theorem realizes : Realizes := Hybrid.realizes_of_unready Hybrid.unready
theorem poolToKeyOnly : PoolToKeyOnly := Hybrid.poolToKeyOnly_of realizes toKeyOnly
theorem poolToLattices : PoolToLattices := Hybrid.poolToLattices_of realizes toLattices
theorem poolToGrid : PoolToGrid := Hybrid.poolToGrid_of realizes toGrid
theorem poolToContinuous : PoolToContinuous := Hybrid.poolToContinuous_of realizes toContinuous
theorem poolForgerCounts : PoolForgerCounts := Hybrid.poolForgerCounts_of realizes forgerCounts

end Glaze.Game
