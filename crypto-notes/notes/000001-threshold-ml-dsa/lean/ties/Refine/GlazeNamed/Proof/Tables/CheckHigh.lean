import Refine.GlazeNamed.Proof.Tables.Curve
import Refine.Glaze.Proof.Tables.Fine
/-! # The pieces of fineHigh pass -/
namespace Refine.Glaze.Tb

theorem high0 : piece true 1 0 (fineHigh.getD 0 []) = true := by decide +kernel
theorem high1 : piece true 1 1 (fineHigh.getD 1 []) = true := by decide +kernel
theorem high2 : piece true 1 2 (fineHigh.getD 2 []) = true := by decide +kernel
theorem high3 : piece true 1 3 (fineHigh.getD 3 []) = true := by decide +kernel
theorem high4 : piece true 1 4 (fineHigh.getD 4 []) = true := by decide +kernel
theorem high5 : piece true 1 5 (fineHigh.getD 5 []) = true := by decide +kernel
theorem high6 : piece true 1 6 (fineHigh.getD 6 []) = true := by decide +kernel
theorem high7 : piece true 1 7 (fineHigh.getD 7 []) = true := by decide +kernel
theorem high_fine : Fine true 1 fineHigh := ⟨fun i hi => by
  interval_cases i
  exacts [high0, high1, high2, high3, high4, high5, high6, high7], by decide +kernel⟩

end Refine.Glaze.Tb
