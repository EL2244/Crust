import Graupel.Statement.RejectionSimulator
open Graupel.Rejection

namespace Mldsa.LawG.VG.VgplanP

def gapChk (s : ℕ) : Bool :=
  (List.range 4095).all (fun i => decide (planMask i + s ≤ planMask (i + 1))) && decide (planMask 4095 + s ≤ Graupel.P4 + planMask 0)

end Mldsa.LawG.VG.VgplanP
