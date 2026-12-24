import Refine.GlazeNamed.Proof.Tables.Curve
import Refine.Glaze.Proof.Tables.Fine
/-! # The pieces of fineNormal pass -/
namespace Refine.Glaze.Tb

theorem normal0 : piece false 1 0 (fineNormal.getD 0 []) = true := by decide +kernel
theorem normal1 : piece false 1 1 (fineNormal.getD 1 []) = true := by decide +kernel
theorem normal2 : piece false 1 2 (fineNormal.getD 2 []) = true := by decide +kernel
theorem normal3 : piece false 1 3 (fineNormal.getD 3 []) = true := by decide +kernel
theorem normal4 : piece false 1 4 (fineNormal.getD 4 []) = true := by decide +kernel
theorem normal5 : piece false 1 5 (fineNormal.getD 5 []) = true := by decide +kernel
theorem normal6 : piece false 1 6 (fineNormal.getD 6 []) = true := by decide +kernel
theorem normal7 : piece false 1 7 (fineNormal.getD 7 []) = true := by decide +kernel
theorem normal_fine : Fine false 1 fineNormal := ⟨fun i hi => by
  interval_cases i
  exacts [normal0, normal1, normal2, normal3, normal4, normal5, normal6, normal7], by decide +kernel⟩

end Refine.Glaze.Tb
