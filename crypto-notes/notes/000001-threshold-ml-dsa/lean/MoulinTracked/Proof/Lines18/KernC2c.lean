import MoulinTracked.Proof.Lines18.KernTab

namespace MoulinTracked.Proof.Lines18.Kern

set_option maxRecDepth 100000

theorem c2c : (chk tb cn1 t2 sA2 16 7 31644826402333332 && chk tb cn1 t2 sB2 16 7 30254761987672268) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines18.Kern
