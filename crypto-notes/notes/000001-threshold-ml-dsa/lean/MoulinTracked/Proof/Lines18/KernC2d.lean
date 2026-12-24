import MoulinTracked.Proof.Lines18.KernTab

namespace MoulinTracked.Proof.Lines18.Kern

set_option maxRecDepth 100000

theorem c2d : (chk tb cn1 t2 sA2 23 7 485719030511861376 && chk tb cn1 t2 sB2 23 7 485731942752904640 &&
    (chk tb cn1 t2 sA2 30 1 116713244731909664 && chk tb cn1 t2 sB2 30 1 117366862650164272)) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines18.Kern
