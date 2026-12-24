import MoulinTracked.Proof.Lines35.KernTab
import MoulinTracked.Proof.Lines35.LayRun

namespace MoulinTracked.Proof.Lines35.Kern

set_option maxRecDepth 100000

theorem c1b : chk tb cn1 t1 sB1 19 19 523014946700492672 = true ∧
    chkB tb cn1 t1 sL01 eu0 ed0 19 19 521574295259272021 = true ∧
    chkB tb cn1 t1 sL01 eu1 ed1 19 19 522186468923599727 = true ∧
    chkB tb cn1 t1 sL01 eu2 ed2 19 19 528494366431942986 = true ∧
    chkB tb cn1 t1 sL01 eu3 ed3 19 19 567452940681172443 = true ∧
    chkB tb cn1 t1 sL01 eu4 ed4 19 19 664728909395872494 = true ∧
    chkB tb cn1 t1 sL11 eu5 ed5 19 19 723187311348243733 = true := by
  decide +kernel

theorem c1mid : chk tb cn1 t1 sB1 38 1 104558082802060960 = true ∧
    chkB tb cn1 t1 sL01 eu0 ed0 38 1 104660529353209681 = true ∧
    chkB tb cn1 t1 sL01 eu1 ed1 38 1 104676798307150371 = true ∧
    chkB tb cn1 t1 sL01 eu2 ed2 38 1 104843533170213276 = true ∧
    chkB tb cn1 t1 sL01 eu3 ed3 38 1 105838642952721558 = true ∧
    chkB tb cn1 t1 sL01 eu4 ed4 38 1 108097785749961206 = true ∧
    chkB tb cn1 t1 sL11 eu5 ed5 38 1 82009565555982049 = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Kern
