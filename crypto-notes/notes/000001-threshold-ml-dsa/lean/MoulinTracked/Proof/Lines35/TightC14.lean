import MoulinTracked.Proof.Lines35.TightRun

namespace MoulinTracked.Proof.Lines35.Tight

set_option maxRecDepth 100000

theorem c_8_31 : (Nat.beq (cnt 0 8 4 31 4) 255552340991664885 && Nat.beq (cnt 1 8 4 31 4) 2796517752916) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Tight
