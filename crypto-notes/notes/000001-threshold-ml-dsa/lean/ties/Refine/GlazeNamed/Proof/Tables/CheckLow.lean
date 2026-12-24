import Refine.GlazeNamed.Proof.Tables.Curve
import Refine.Glaze.Proof.Tables.Fine
/-! # The pieces of fineLow pass -/
namespace Refine.Glaze.Tb

theorem low0 : piece true (-1) 0 (fineLow.getD 0 []) = true := by decide +kernel
theorem low1 : piece true (-1) 1 (fineLow.getD 1 []) = true := by decide +kernel
theorem low2 : piece true (-1) 2 (fineLow.getD 2 []) = true := by decide +kernel
theorem low3 : piece true (-1) 3 (fineLow.getD 3 []) = true := by decide +kernel
theorem low4 : piece true (-1) 4 (fineLow.getD 4 []) = true := by decide +kernel
theorem low5 : piece true (-1) 5 (fineLow.getD 5 []) = true := by decide +kernel
theorem low6 : piece true (-1) 6 (fineLow.getD 6 []) = true := by decide +kernel
theorem low7 : piece true (-1) 7 (fineLow.getD 7 []) = true := by decide +kernel
theorem low_fine : Fine true (-1) fineLow := ⟨fun i hi => by
  interval_cases i
  exacts [low0, low1, low2, low3, low4, low5, low6, low7], by decide +kernel⟩

end Refine.Glaze.Tb
