import MoulinTracked.Proof.Lines18.TightRun

namespace MoulinTracked.Proof.Lines18.Tight

set_option maxRecDepth 100000

theorem c_12_12 : (Nat.beq (cnt 0 12 6 12 6) 165118397552874742 && Nat.beq (cnt 1 12 6 12 6) 2644821244166) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines18.Tight
