import MoulinTracked.Proof.Lines18.TightRun

namespace MoulinTracked.Proof.Lines18.Tight

set_option maxRecDepth 100000

theorem c_0_12 : (Nat.beq (cnt 0 0 11 12 6) 356155559904877484 && Nat.beq (cnt 1 0 11 12 6) 3740443163860) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines18.Tight
