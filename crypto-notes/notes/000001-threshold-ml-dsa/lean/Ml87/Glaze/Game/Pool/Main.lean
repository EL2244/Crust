import Ml87.Glaze.Game.Proof.Pool.Most
import Ml87.Glaze.Game.Proof.Pool.Unready
import Ml87.Glaze.Game.Main
-- A copy of `Glaze.Game.Pool.Main` at the constants of ML-DSA-87.
/-! # Glaze with its pool: the theorems -/
namespace Glaze.Game

theorem realizes : Realizes := Hybrid.realizes_of_unready Hybrid.unready
theorem poolToKeyOnly : PoolToKeyOnly := Hybrid.poolToKeyOnly_of realizes toKeyOnly
theorem poolToLattices : PoolToLattices := Hybrid.poolToLattices_of realizes toLattices
theorem poolForgerCounts : PoolForgerCounts := Hybrid.poolForgerCounts_of realizes forgerCounts

end Glaze.Game
