import RobustTables.Proof.Both.Join
import RobustTables.Proof.Both.Ends
import RobustTables.Proof.Both.Real
import RobustTables.Proof.Both.Feigned
import RobustTables.Proof.Both.Tables
import RobustTables.Proof.Both.Guesses
import RobustTables.Proof.Both.Clashes
import RobustTables.Proof.Both.Truth
import RobustTables.Proof.Both.KeepsCore
import RobustTables.Proof.Both.KeepsMove
import RobustTables.Proof.Both.KeepsTurn
import RobustTables.Proof.Both.OnMove
import RobustTables.Proof.Both.OnSmall
import RobustTables.Proof.Both.OnProve
import RobustTables.Proof.Both.OnAnswer
import RobustTables.Proof.Both.OnSign
import RobustTables.Proof.Both.OnPoint
import RobustTables.Proof.Sworn
import RobustTables.Proof.Run

/-! # Accounts beside the run: the claims, from the rows of the account of a run -/
namespace RobustTables.Both

theorem logs_of_rows (rows : RunRows) : Logs := logs_of real feigned early tables clashes guesses keepsCore
  (onMove_of (keepsMove_of keepsCore) (keepsTurn_of keepsCore)) onSmall (onProve_of (truth_of rows)) onAnswer onSign onPoint
theorem sim_of_rows (rows : RunRows) : BothSim := bothSim_of (logs_of_rows rows) counts
theorem step_of_rows (rows : RunRows) : BothStep := bothStep_of (sim_of_rows rows) runStep
theorem numbers_of_rows (rows : RunRows) : BothNumbers :=
  bothNumbers_of (logs_of_rows rows) counts runStep (inNumbers_of aheadStep afterStep noiseStep lowerStep bareStep)

end RobustTables.Both
