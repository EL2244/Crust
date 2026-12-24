import Ml87.Glaze.Game.Grid.Main
/-! # Glaze at ML-DSA-87: the ends at grid MLWE -/
namespace Ml87.Glaze
open _root_.Glaze

theorem toGrid : Game.ToGrid := Game.toGrid
theorem budget : Game.Budget := Game.budget
theorem keeps : Game.Keeps := Game.keeps
theorem gridCost : Game.GridCost := Game.gridCost
theorem poolToGrid : Game.PoolToGrid := Game.poolToGrid
theorem wholeToGrid : Game.WholeToGrid := Game.wholeToGrid

end Ml87.Glaze
