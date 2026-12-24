import MoulinTracked.Proof.Lines35.TightRun

namespace MoulinTracked.Proof.Lines35.Tight

set_option maxRecDepth 100000

theorem c_4_22 : (Nat.beq (cnt 0 4 4 22 9) 574947359903807168 && Nat.beq (cnt 1 4 4 22 9) 6745017993443) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Tight
