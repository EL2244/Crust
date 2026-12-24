import MoulinTracked.Proof.Lines18.TightRun

namespace MoulinTracked.Proof.Lines18.Tight

set_option maxRecDepth 100000

theorem c_0_0 : (Nat.beq (cnt 0 0 11 0 11) 613792662736266062 && Nat.beq (cnt 1 0 11 0 11) 8945865280812) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines18.Tight
