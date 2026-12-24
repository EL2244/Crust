import MoulinTracked.Proof.Lines18.KernTab

namespace MoulinTracked.Proof.Lines18.Kern

set_option maxRecDepth 100000

theorem c1d : (chk tb cn1 t1 sA1 27 8 542672256360070912 && chk tb cn1 t1 sB1 27 8 497479798568576832 &&
    (chk tb cn1 t1 sA1 35 1 117460310650516624 && chk tb cn1 t1 sB1 35 1 108456663920618816)) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines18.Kern
