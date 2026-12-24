import Graupel.Proof.GNormADefs
import Graupel.Proof.Rejection.NumL4Chk

namespace Mldsa.LawG.At120.Hl4
set_option maxRecDepth 100000

theorem eOK6 : EOK 31 15 kk6 eT6 := by
  unfold EOK
  intro r hr
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hr
  clear hr
  interval_cases r <;> decide +kernel
theorem sOK6 : SOK 6 Num.L4.T6 eT6 sT6 := by unfold SOK; decide +kernel
theorem tot6 : tot Num.L4.T6 sT6 ≤ 1 / 2 ^ 41 := by decide +kernel

end Mldsa.LawG.At120.Hl4
