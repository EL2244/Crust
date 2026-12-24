import MoulinTracked.Proof.Lines35.TightRun

namespace MoulinTracked.Proof.Lines35.Tight

set_option maxRecDepth 100000

theorem c_22_9 : (Nat.beq (cnt 0 22 4 9 9) 568818772371519153 && Nat.beq (cnt 1 22 4 9 9) 8157403983582) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Tight
