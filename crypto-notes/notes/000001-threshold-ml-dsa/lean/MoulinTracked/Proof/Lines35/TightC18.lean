import MoulinTracked.Proof.Lines35.TightRun

namespace MoulinTracked.Proof.Lines35.Tight

set_option maxRecDepth 100000

theorem c_12_22 : (Nat.beq (cnt 0 12 4 22 9) 569289157539894297 && Nat.beq (cnt 1 12 4 22 9) 7857762723084) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Tight
