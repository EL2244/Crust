import MoulinTracked.Proof.Lines35.KernTab
import MoulinTracked.Proof.Lines35.LayRun

namespace MoulinTracked.Proof.Lines35.Kern

set_option maxRecDepth 100000

theorem c0f : chk tb cn1 t0 sB0 29 5 414694285746415424 = true ∧
    chkB tb cn1 t0 sL00 eu0 ed0 29 5 413537999697346531 = true ∧
    chkB tb cn1 t0 sL00 eu1 ed1 29 5 413819878302214060 = true ∧
    chkB tb cn1 t0 sL00 eu2 ed2 29 5 416715647544439000 = true ∧
    chkB tb cn1 t0 sL00 eu3 ed3 29 5 434260678139904500 = true ∧
    chkB tb cn1 t0 sL00 eu4 ed4 29 5 475784371592321441 = true ∧
    chkB tb cn1 t0 sL10 eu5 ed5 29 5 400363717385932957 = true := by
  decide +kernel

theorem c0mid : chk tb cn1 t0 sB0 34 1 110549308782570576 = true ∧
    chkB tb cn1 t0 sL00 eu0 ed0 34 1 110561932131819881 = true ∧
    chkB tb cn1 t0 sL00 eu1 ed1 34 1 110589691058111855 = true ∧
    chkB tb cn1 t0 sL00 eu2 ed2 34 1 110874336001221728 = true ∧
    chkB tb cn1 t0 sL00 eu3 ed3 34 1 112578960619102068 = true ∧
    chkB tb cn1 t0 sL00 eu4 ed4 34 1 116485618459038943 = true ∧
    chkB tb cn1 t0 sL10 eu5 ed5 34 1 89747916549869522 = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Kern
