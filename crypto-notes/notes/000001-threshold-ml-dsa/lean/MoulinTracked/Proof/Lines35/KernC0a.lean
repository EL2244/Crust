import MoulinTracked.Proof.Lines35.KernTab
import MoulinTracked.Proof.Lines35.LayRun

namespace MoulinTracked.Proof.Lines35.Kern

set_option maxRecDepth 100000

theorem c0a : chk tb cn1 t0 sB0 0 6 1073780318 = true ∧
    chkB tb cn1 t0 sL00 eu0 ed0 0 6 287383886981844 = true ∧
    chkB tb cn1 t0 sL00 eu1 ed1 0 6 315025913335809 = true ∧
    chkB tb cn1 t0 sL00 eu2 ed2 0 6 651582777661985 = true ∧
    chkB tb cn1 t0 sL00 eu3 ed3 0 6 5787175417225925 = true ∧
    chkB tb cn1 t0 sL00 eu4 ed4 0 6 76806165230286904 = true ∧
    chkB tb cn1 t0 sL10 eu5 ed5 0 6 51918445109888858 = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Kern
