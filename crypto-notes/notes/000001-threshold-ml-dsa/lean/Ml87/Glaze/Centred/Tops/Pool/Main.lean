import Ml87.Glaze.Centred.Game.Pool.Main
-- A copy of `Glaze.Centred.Tops.Pool.Main` at the constants of ML-DSA-87.
/-! # Glaze with the centred row at ML-DSA-87: the pool -/
namespace Ml87.Glaze.Centred
open _root_.Glaze

theorem realizes : _root_.Glaze.Game.Realizes := _root_.Glaze.Game.realizes
theorem poolToKeyOnly : _root_.Glaze.Game.PoolToKeyOnly := _root_.Glaze.Game.poolToKeyOnly
theorem poolForgerCounts : _root_.Glaze.Game.PoolForgerCounts := _root_.Glaze.Game.poolForgerCounts

end Ml87.Glaze.Centred
