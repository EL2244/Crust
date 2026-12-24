import MoulinTracked.Proof.Lines35.KernTab
import MoulinTracked.Proof.Lines35.LayRun

namespace MoulinTracked.Proof.Lines35.Kern

set_option maxRecDepth 100000

theorem c0d : chk tb cn1 t0 sB0 18 6 6000919123438638 = true ∧
    chkB tb cn1 t0 sL00 eu0 ed0 18 6 6302374990381442 = true ∧
    chkB tb cn1 t0 sL00 eu1 ed1 18 6 6348117867648864 = true ∧
    chkB tb cn1 t0 sL00 eu2 ed2 18 6 6824123836983606 = true ∧
    chkB tb cn1 t0 sL00 eu3 ed3 18 6 9948944535601428 = true ∧
    chkB tb cn1 t0 sL00 eu4 ed4 18 6 19062855704518638 = true ∧
    chkB tb cn1 t0 sL10 eu5 ed5 18 6 85639353842080405 = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Kern
