import MoulinTracked.Proof.Lines35.TightRun

namespace MoulinTracked.Proof.Lines35.Tight

set_option maxRecDepth 100000

theorem c_4_31 : (Nat.beq (cnt 0 4 4 31 4) 256341518794819382 && Nat.beq (cnt 1 4 4 31 4) 2534159013128) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Tight
