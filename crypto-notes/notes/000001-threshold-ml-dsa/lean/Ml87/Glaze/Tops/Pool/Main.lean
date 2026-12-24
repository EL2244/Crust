import Ml87.Glaze.Game.Pool.Main
/-! # Glaze at ML-DSA-87: the pool -/
namespace Ml87.Glaze
open _root_.Glaze

theorem realizes : Game.Realizes := Game.realizes
theorem poolToKeyOnly : Game.PoolToKeyOnly := Game.poolToKeyOnly
theorem poolToLattices : Game.PoolToLattices := Game.poolToLattices
theorem poolForgerCounts : Game.PoolForgerCounts := Game.poolForgerCounts

end Ml87.Glaze
