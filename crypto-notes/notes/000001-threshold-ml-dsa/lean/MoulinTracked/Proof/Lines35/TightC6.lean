import MoulinTracked.Proof.Lines35.TightRun

namespace MoulinTracked.Proof.Lines35.Tight

set_option maxRecDepth 100000

theorem c_4_9 : (Nat.beq (cnt 0 4 4 9 9) 602497980146254796 && Nat.beq (cnt 1 4 4 9 9) 9005970615879) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Tight
