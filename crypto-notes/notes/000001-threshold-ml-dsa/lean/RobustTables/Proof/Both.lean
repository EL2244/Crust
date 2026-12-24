import RobustTables.Proof.Both.Whole
import RobustTables.Proof.Both.Signs
import RobustTables.Proof.Both.Rows
import RobustTables.Proof.Both.RowsCleared
import RobustTables.Proof.Both.RowsShape

/-! # Accounts beside the run: the claims

The claims on rows are proved in `Rows`, `RowsCleared` and `RowsShape`. -/
namespace RobustTables

theorem bothSim : BothSim := Both.sim_of_rows runRows
theorem bothStep : BothStep := Both.step_of_rows runRows
theorem bothReduces : BothReduces := Both.bothReduces_of (Both.logs_of_rows runRows)
theorem bothSigns : BothSigns := Both.signatures
theorem bothNumbers : BothNumbers := Both.numbers_of_rows runRows

end RobustTables
