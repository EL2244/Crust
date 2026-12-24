import Glaze.Finer.Game.Proof.Grid
import Glaze.Finer.Game.Proof.GridRows
import Glaze.Finer.Game.Proof.GridStep
import Glaze.Finer.Game.Argument.Main
/-! # Glaze at `T < N`: the theorems that end at grid MLWE -/
namespace Glaze.Game

theorem toGrid : ToGrid := toGrid_of toKeyOnly JointTest.ends
theorem budget : Budget := rows_budget
theorem keeps : Keeps := trials_kept
theorem gridCost : GridCost := gridStep_cost
theorem poolToGrid : PoolToGrid := Hybrid.poolToGrid_of realizes toGrid
theorem wholeToGrid : WholeToGrid := Argument.wholeToGrid_of argues poolToGrid

end Glaze.Game
