import Ml87.Glaze.Centred.Game.Proof.Grid
import Ml87.Glaze.Centred.Game.Proof.GridRows
import Ml87.Glaze.Centred.Game.Proof.GridStep
import Ml87.Glaze.Centred.Game.Argument.Main
-- A copy of `Glaze.Centred.Game.Grid.Main` at the constants of ML-DSA-87.
/-! # Glaze: the theorems that end at lattice problems -/
namespace Glaze.Game

theorem toGrid : ToGrid := toGrid_of toKeyOnly JointTest.ends
theorem budget : Budget := rows_budget
theorem keeps : Keeps := trials_kept
theorem gridCost : GridCost := gridStep_cost
theorem poolToGrid : PoolToGrid := Hybrid.poolToGrid_of realizes toGrid
theorem wholeToGrid : WholeToGrid := Argument.wholeToGrid_of argues poolToGrid
theorem toLattices : ToLattices := toLattices_of toKeyOnly JointTest.ends
theorem poolToLattices : PoolToLattices := Hybrid.poolToLattices_of realizes toLattices
theorem wholeToLattices : WholeToLattices := Argument.whole_of (fun _ _ _ _ _ _ m c e => m _ (c e)) argues poolToLattices

end Glaze.Game
