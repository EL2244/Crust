import MoulinTracked.Proof.Lines35.TightRun

namespace MoulinTracked.Proof.Lines35.Tight

set_option maxRecDepth 100000

theorem c_22_31 : (Nat.beq (cnt 0 22 4 31 4) 265351207240500969 && Nat.beq (cnt 1 22 4 31 4) 3658782150026) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Tight
