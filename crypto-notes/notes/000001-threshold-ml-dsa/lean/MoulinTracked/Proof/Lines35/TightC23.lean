import MoulinTracked.Proof.Lines35.TightRun

namespace MoulinTracked.Proof.Lines35.Tight

set_option maxRecDepth 100000

theorem c_16_22 : (Nat.beq (cnt 0 16 4 22 9) 565923560740795070 && Nat.beq (cnt 1 16 4 22 9) 8444205085697) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Tight
