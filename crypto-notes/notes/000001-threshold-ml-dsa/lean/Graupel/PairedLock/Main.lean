import Graupel.PairedLock.Statement
import Graupel.PairedLock.Proof.Leader
/-! # The top theorems on the paired lock -/
namespace Graupel.PairedLock

theorem shut_claim : ShutClaim := shut
theorem release_claim : ReleaseClaim := release
theorem empty_rows_claim : EmptyRowsClaim := emptyRows
theorem digit_claim : DigitClaim := digit
theorem single_lane_fails : SingleLaneFails := singleLaneFails

end Graupel.PairedLock
