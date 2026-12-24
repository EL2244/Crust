import MoulinTracked.Proof.Lines18.TightRun

namespace MoulinTracked.Proof.Lines18.Tight

set_option maxRecDepth 100000

theorem c_12_0 : (Nat.beq (cnt 0 12 6 0 11) 356155559904877484 && Nat.beq (cnt 1 12 6 0 11) 3740443163860) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines18.Tight
