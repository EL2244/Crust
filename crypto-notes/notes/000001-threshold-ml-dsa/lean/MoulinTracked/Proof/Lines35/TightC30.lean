import MoulinTracked.Proof.Lines35.TightRun

namespace MoulinTracked.Proof.Lines35.Tight

set_option maxRecDepth 100000

theorem c_22_22 : (Nat.beq (cnt 0 22 4 22 9) 531399062361370798 && Nat.beq (cnt 1 22 4 22 9) 8074960203287) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Tight
