import MoulinTracked.Proof.Lines18.KernTab

namespace MoulinTracked.Proof.Lines18.Kern

set_option maxRecDepth 100000

theorem c1c : (chk tb cn1 t1 sA1 18 9 29585831061194492 && chk tb cn1 t1 sB1 18 9 24600676603850256) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines18.Kern
