import MoulinTracked.Proof.Lines35.KernTab
import MoulinTracked.Proof.Lines35.LayRun

namespace MoulinTracked.Proof.Lines35.Kern

set_option maxRecDepth 100000

theorem c0b : chk tb cn1 t0 sB0 6 6 7975709640 = true ∧
    chkB tb cn1 t0 sL00 eu0 ed0 6 6 41696661450 = true ∧
    chkB tb cn1 t0 sL00 eu1 ed1 6 6 43040555417 = true ∧
    chkB tb cn1 t0 sL00 eu2 ed2 6 6 57725586127 = true ∧
    chkB tb cn1 t0 sL00 eu3 ed3 6 6 186308565161 = true ∧
    chkB tb cn1 t0 sL00 eu4 ed4 6 6 892290225430 = true ∧
    chkB tb cn1 t0 sL10 eu5 ed5 6 6 1868849807026105 = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Kern
