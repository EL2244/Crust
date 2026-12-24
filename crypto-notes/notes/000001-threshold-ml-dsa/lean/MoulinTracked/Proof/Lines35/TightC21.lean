import MoulinTracked.Proof.Lines35.TightRun

namespace MoulinTracked.Proof.Lines35.Tight

set_option maxRecDepth 100000

theorem c_16_9 : (Nat.beq (cnt 0 16 4 9 9) 571070189209988772 && Nat.beq (cnt 1 16 4 9 9) 8821552712374) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Tight
