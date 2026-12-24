import MoulinTracked.Proof.Lines35.TightRun

namespace MoulinTracked.Proof.Lines35.Tight

set_option maxRecDepth 100000

theorem c_8_0 : (Nat.beq (cnt 0 8 4 0 9) 582738637850661185 && Nat.beq (cnt 1 8 4 0 9) 8998849006568) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Tight
