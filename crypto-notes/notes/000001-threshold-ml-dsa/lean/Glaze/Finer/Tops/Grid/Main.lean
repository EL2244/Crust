import Glaze.Finer.Game.Grid.Main
/-! # Glaze at ML-DSA-65 with cells of 11 bits: the ends at grid MLWE -/
namespace Glaze.Finer
open _root_.Glaze

theorem toGrid : _root_.Glaze.Game.ToGrid := _root_.Glaze.Game.toGrid
theorem budget : _root_.Glaze.Game.Budget := _root_.Glaze.Game.budget
theorem keeps : _root_.Glaze.Game.Keeps := _root_.Glaze.Game.keeps
theorem gridCost : _root_.Glaze.Game.GridCost := _root_.Glaze.Game.gridCost
theorem poolToGrid : _root_.Glaze.Game.PoolToGrid := _root_.Glaze.Game.poolToGrid
theorem wholeToGrid : _root_.Glaze.Game.WholeToGrid := _root_.Glaze.Game.wholeToGrid

end Glaze.Finer
