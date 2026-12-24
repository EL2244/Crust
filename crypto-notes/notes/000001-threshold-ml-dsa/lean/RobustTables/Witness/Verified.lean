import RobustTables.Witness.VerifiedRows
import RobustTables.Proof.Rate
import RobustTables.Proof.Verified

/-! # The claim on signatures but for hints, on the rows, from the proved claims -/
namespace RobustTables.Witness

theorem verified_on_rows : VerifiedOnRows := verified_on_rows_of progress fewBlank skippedFew verifiedOften lowMissSmall
theorem verified_on_all_rows : VerifiedOnAllRows := verified_on_all_rows_of progress fewBlank skippedFew verifiedOften lowMissSmall

end RobustTables.Witness
