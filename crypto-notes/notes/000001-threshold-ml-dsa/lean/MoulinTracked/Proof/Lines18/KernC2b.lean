import MoulinTracked.Proof.Lines18.KernTab

namespace MoulinTracked.Proof.Lines18.Kern

set_option maxRecDepth 100000

theorem c2b : (chk tb cn1 t2 sA2 8 8 101568921958919 && chk tb cn1 t2 sB2 8 8 79171051979794) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines18.Kern
