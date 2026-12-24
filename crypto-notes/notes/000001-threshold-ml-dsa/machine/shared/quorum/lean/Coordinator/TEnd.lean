import Coordinator.TTop
import Moulin.Fits
/-! The end theorem on tables. -/
namespace Threshold.Moulin.Out
noncomputable def reductionT := reduceG C.tailT E2E.RO.finHeld JCode.entry fits
/-- **Unless a session has no good party, an entry that passes the tests of an honest keeper is true at each honest end, the rows of honest
parties agree on their pair, and stored shares of one name hold the same keys.** -/
theorem tables : Tables JCode.entry reductionT := refines.elim fun _ h => C.tables_of h.1
end Threshold.Moulin.Out
