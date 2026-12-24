import MoulinTracked.Proof.Lines18.KernTab

namespace MoulinTracked.Proof.Lines18.Kern

set_option maxRecDepth 100000

theorem c2a : (chk tb cn1 t2 sA2 0 8 279636168336542 && chk tb cn1 t2 sB2 0 8 1489923775) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines18.Kern
