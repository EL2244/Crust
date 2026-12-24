import Glaze.Centred.Game.Pool.Main
-- A copy of `Glaze.Finer.Tops.Pool.Main` for lists of rows, files and three widths.
/-! # Glaze with the centred row at ML-DSA-65: the pool -/
namespace Glaze.Centred
open _root_.Glaze

theorem realizes : _root_.Glaze.Game.Realizes := _root_.Glaze.Game.realizes
theorem poolToKeyOnly : _root_.Glaze.Game.PoolToKeyOnly := _root_.Glaze.Game.poolToKeyOnly
theorem poolForgerCounts : _root_.Glaze.Game.PoolForgerCounts := _root_.Glaze.Game.poolForgerCounts

end Glaze.Centred
