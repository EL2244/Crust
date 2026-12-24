import MoulinTracked.Proof.Lines18.TightRun

namespace MoulinTracked.Proof.Lines18.Tight

set_option maxRecDepth 100000

theorem c_11_11 : (Nat.beq (cnt 0 11 1 11 1) 0 && Nat.beq (cnt 1 11 1 11 1) 0) = true := by
  decide +kernel

theorem c_11_12 : (Nat.beq (cnt 0 11 1 12 6) 46901102137743316 && Nat.beq (cnt 1 11 1 12 6) 562764038944) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines18.Tight
