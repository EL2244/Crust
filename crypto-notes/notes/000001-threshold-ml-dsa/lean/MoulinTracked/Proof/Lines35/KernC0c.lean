import MoulinTracked.Proof.Lines35.KernTab
import MoulinTracked.Proof.Lines35.LayRun

namespace MoulinTracked.Proof.Lines35.Kern

set_option maxRecDepth 100000

theorem c0c : chk tb cn1 t0 sB0 12 6 25584478238747 = true ∧
    chkB tb cn1 t0 sL00 eu0 ed0 12 6 38187798653382 = true ∧
    chkB tb cn1 t0 sL00 eu1 ed1 12 6 38809912692428 = true ∧
    chkB tb cn1 t0 sL00 eu2 ed2 12 6 45393557142423 = true ∧
    chkB tb cn1 t0 sL00 eu3 ed3 12 6 93241395106308 = true ∧
    chkB tb cn1 t0 sL00 eu4 ed4 12 6 270493298972085 = true ∧
    chkB tb cn1 t0 sL10 eu5 ed5 12 6 13637855585625650 = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Kern
