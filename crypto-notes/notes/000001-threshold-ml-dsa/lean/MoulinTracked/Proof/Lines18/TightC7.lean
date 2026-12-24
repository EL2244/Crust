import MoulinTracked.Proof.Lines18.TightRun

namespace MoulinTracked.Proof.Lines18.Tight

set_option maxRecDepth 100000

theorem c_12_11 : (Nat.beq (cnt 0 12 6 11 1) 46901102137743316 && Nat.beq (cnt 1 12 6 11 1) 562764038944) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines18.Tight
