import MoulinTracked.Proof.Lines35.KernTab
import MoulinTracked.Proof.Lines35.LayRun

namespace MoulinTracked.Proof.Lines35.Kern

set_option maxRecDepth 100000

theorem c0e : chk tb cn1 t0 sB0 24 5 99301060833620752 = true ∧
    chkB tb cn1 t0 sL00 eu0 ed0 24 5 98750630144212535 = true ∧
    chkB tb cn1 t0 sL00 eu1 ed1 24 5 99028944633022245 = true ∧
    chkB tb cn1 t0 sL00 eu2 ed2 24 5 101900911648978687 = true ∧
    chkB tb cn1 t0 sL00 eu3 ed3 24 5 119797694367224766 = true ∧
    chkB tb cn1 t0 sL00 eu4 ed4 24 5 165479813918209172 = true ∧
    chkB tb cn1 t0 sL10 eu5 ed5 24 5 227977074656077018 = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Kern
