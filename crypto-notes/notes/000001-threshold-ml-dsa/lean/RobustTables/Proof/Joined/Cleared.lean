import RobustTables.Proof.Joined.ClearedOf
import RobustTables.Proof.Joined.Rows

/-! # The joined account of a run: the claim on entries -/
namespace RobustTables

/-- **Under an honest coordinator, entries that do not sum to zero leave a false or missing account.** -/
theorem joinedCleared : JoinedCleared := Knots.cleared_of Knots.rowsAny

end RobustTables
