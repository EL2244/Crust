import MoulinTracked.Proof.Lines35.TightRun

namespace MoulinTracked.Proof.Lines35.Tight

set_option maxRecDepth 100000

theorem c_30_9 : (Nat.beq (cnt 0 30 4 9 9) 572048466982014976 && Nat.beq (cnt 1 30 4 9 9) 6989224430047) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Tight
