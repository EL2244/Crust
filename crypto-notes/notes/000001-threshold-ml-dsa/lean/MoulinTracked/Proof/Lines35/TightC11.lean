import MoulinTracked.Proof.Lines35.TightRun

namespace MoulinTracked.Proof.Lines35.Tight

set_option maxRecDepth 100000

theorem c_8_9 : (Nat.beq (cnt 0 8 4 9 9) 552619647610936042 && Nat.beq (cnt 1 8 4 9 9) 8659562814058) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Tight
