import Graupel.Proof.GNormADefs
import Graupel.Proof.Rejection.NumL4Chk

namespace Mldsa.LawG.At120.Hl4
set_option maxRecDepth 100000

theorem kOK6 : KOK 6 31 kk6 := by unfold KOK; decide +kernel
theorem kOK12 : KOK 12 16 kk12 := by unfold KOK; decide +kernel
theorem kOK30 : KOK 30 9 kk30 := by unfold KOK; decide +kernel
theorem eOK12 : EOK 16 8 kk12 eT12 := by unfold EOK; decide +kernel
theorem eOK30 : EOK 9 1 kk30 eT30 := by unfold EOK; decide +kernel
theorem sOK12 : SOK 12 Num.L4.T12 eT12 sT12 := by unfold SOK; decide +kernel
theorem sOK30 : SOK 30 Num.L4.T30 eT30 sT30 := by unfold SOK; decide +kernel
theorem tot12 : tot Num.L4.T12 sT12 ≤ 1 / 2 ^ 21 := by decide +kernel
theorem tot30 : tot Num.L4.T30 sT30 ≤ 1 / 2 ^ 7 := by decide +kernel

end Mldsa.LawG.At120.Hl4
