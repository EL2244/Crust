import MoulinTracked.Proof.Lines18.KernTab

namespace MoulinTracked.Proof.Lines18.Kern

set_option maxRecDepth 100000

theorem c1a : (chk tb cn1 t1 sA1 0 9 1990904862615528 && chk tb cn1 t1 sB1 0 9 1080706534) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines18.Kern
