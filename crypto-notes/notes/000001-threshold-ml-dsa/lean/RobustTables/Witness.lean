import RobustTables.Main
import RobustTables.Witness.Rows
import RobustTables.Witness.FoulReach
import RobustTables.Witness.Signs
import RobustTables.Witness.Names
import RobustTables.Witness.Controls
import RobustTables.Witness.Counts
import RobustTables.Witness.CountsEvents
import RobustTables.Witness.Chosen
import RobustTables.Witness.SwornLedger
import RobustTables.Witness.SwornControl
import RobustTables.Witness.SwornRunFirst
import RobustTables.Witness.SwornRunKept
import RobustTables.Witness.SwornWins
import RobustTables.Witness.SwornVeil
import RobustTables.Witness.SwornPoint
import RobustTables.Witness.SwornBlame
import RobustTables.Witness.SwornBlameNamed
import RobustTables.Witness.Run
import RobustTables.Witness.Both
import RobustTables.Witness.BothBlameAll
import RobustTables.Witness.Rate
import RobustTables.Witness.RateRefill
import RobustTables.Witness.RateLimits
import RobustTables.Witness.Verified

/-! # Robust Frazil: witnesses that read the theorems -/
namespace RobustTables.Witness

/-- On both rows the coordinator signs after an event, under the zero key, zero noise and a constant hash. -/
theorem signs_after_event : SignsAfterEvent := rows_sign_after_event_of Main.progress

end RobustTables.Witness
