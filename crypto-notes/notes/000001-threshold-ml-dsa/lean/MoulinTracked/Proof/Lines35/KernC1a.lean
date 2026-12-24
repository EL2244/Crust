import MoulinTracked.Proof.Lines35.KernTab
import MoulinTracked.Proof.Lines35.LayRun

namespace MoulinTracked.Proof.Lines35.Kern

set_option maxRecDepth 100000

theorem c1a : chk tb cn1 t1 sB1 0 19 2646382946151 = true ∧
    chkB tb cn1 t1 sL01 eu0 ed0 0 19 293071786768073 = true ∧
    chkB tb cn1 t1 sL01 eu1 ed1 0 19 320821958191541 = true ∧
    chkB tb cn1 t1 sL01 eu2 ed2 0 19 658500375137137 = true ∧
    chkB tb cn1 t1 sL01 eu3 ed3 0 19 5800610732706358 = true ∧
    chkB tb cn1 t1 sL01 eu4 ed4 0 19 76805887113028170 = true ∧
    chkB tb cn1 t1 sL11 eu5 ed5 0 19 62002723256198409 = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Kern
