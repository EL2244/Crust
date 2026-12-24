import Glaze.Centred.Game.Grid.Main
-- A copy of `Glaze.Finer.Tops.Grid.Main` for lists of rows, files and three widths.
/-! # Glaze at ML-DSA-65 with the centred row: the ends at grid MLWE, and at MLWE where `T = N` -/
namespace Glaze.Centred
open _root_.Glaze

theorem toGrid : _root_.Glaze.Game.ToGrid := _root_.Glaze.Game.toGrid
theorem budget : _root_.Glaze.Game.Budget := _root_.Glaze.Game.budget
theorem keeps : _root_.Glaze.Game.Keeps := _root_.Glaze.Game.keeps
theorem gridCost : _root_.Glaze.Game.GridCost := _root_.Glaze.Game.gridCost
theorem poolToGrid : _root_.Glaze.Game.PoolToGrid := _root_.Glaze.Game.poolToGrid
theorem wholeToGrid : _root_.Glaze.Game.WholeToGrid := _root_.Glaze.Game.wholeToGrid
theorem toLattices : _root_.Glaze.Game.ToLattices := _root_.Glaze.Game.toLattices
theorem poolToLattices : _root_.Glaze.Game.PoolToLattices := _root_.Glaze.Game.poolToLattices
theorem wholeToLattices : _root_.Glaze.Game.WholeToLattices := _root_.Glaze.Game.wholeToLattices

end Glaze.Centred
