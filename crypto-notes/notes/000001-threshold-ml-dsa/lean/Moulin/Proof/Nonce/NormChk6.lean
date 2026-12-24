import Moulin.Proof.Nonce.NormDefs
import Moulin.Proof.Renyi.NumL4Chk

open Finset
open scoped Nat

namespace Moulin.Proof.Renyi.K21.Hl4

set_option maxRecDepth 100000

theorem kOK6 : KOK 6 31 kk6 := by unfold KOK; decide +kernel
theorem eOK6 : EOK 31 15 kk6 eT6 := by unfold EOK; decide +kernel
theorem sOK6 : SOK 6 Num.L4.T6 eT6 sT6 := by unfold SOK; decide +kernel
theorem tot6 : tot Num.L4.T6 sT6 ≤ 147 / 2 ^ 50 := by decide +kernel

end Moulin.Proof.Renyi.K21.Hl4
