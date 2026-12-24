import MoulinTracked.Proof.Lines35.TightRun

namespace MoulinTracked.Proof.Lines35.Tight

set_option maxRecDepth 100000

theorem c_0_9 : (Nat.beq (cnt 0 0 4 9 9) 604162204439879745 && Nat.beq (cnt 1 0 4 9 9) 8408269727496) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Tight
