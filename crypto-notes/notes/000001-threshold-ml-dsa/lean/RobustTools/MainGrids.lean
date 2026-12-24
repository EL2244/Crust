import RobustTools.Proof.Grids.Rows
import RobustTools.Proof.Grids.Alike
import RobustTools.Proof.Grids.Sound
import RobustTools.Proof.Grids.Verdict
import RobustTools.Proof.Grids.View
/-! # Accounts on grids: the claims hold -/
namespace RobustTools

theorem loneRow : LoneRow := Grids.loneRow
theorem gridRows : GridRows := Grids.gridRows
theorem gridDelta : GridDelta := Grids.gridDelta
theorem gridTrue : GridTrue := Grids.gridTrue
theorem gridRounds : GridRounds := Grids.gridRounds
theorem gridSound : GridSound := Grids.gridSound
theorem gridAccounts : GridAccounts := Grids.gridAccounts
theorem gridVerdict : GridVerdict := Grids.gridVerdict

end RobustTools
