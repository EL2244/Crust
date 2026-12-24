import Glaze.Centred.Game.Proof.Pool.Most
import Glaze.Centred.Game.Proof.Pool.Unready
import Glaze.Centred.Game.Main
-- A copy of a part of `Glaze.Game.Pool.Main` for lists of rows, files and three widths.
/-! # Glaze with its pool: the theorems -/
namespace Glaze.Game

theorem realizes : Realizes := Hybrid.realizes_of_unready Hybrid.unready
theorem poolToKeyOnly : PoolToKeyOnly := Hybrid.poolToKeyOnly_of realizes toKeyOnly
theorem poolForgerCounts : PoolForgerCounts := Hybrid.poolForgerCounts_of realizes forgerCounts

end Glaze.Game
