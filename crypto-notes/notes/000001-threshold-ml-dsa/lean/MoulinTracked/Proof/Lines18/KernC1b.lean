import MoulinTracked.Proof.Lines18.KernTab

namespace MoulinTracked.Proof.Lines18.Kern

set_option maxRecDepth 100000

theorem c1b : (chk tb cn1 t1 sA1 9 9 28605619951078 && chk tb cn1 t1 sB1 9 9 10540321235039) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines18.Kern
