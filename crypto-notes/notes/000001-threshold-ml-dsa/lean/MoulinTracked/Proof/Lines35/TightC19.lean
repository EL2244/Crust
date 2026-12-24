import MoulinTracked.Proof.Lines35.TightRun

namespace MoulinTracked.Proof.Lines35.Tight

set_option maxRecDepth 100000

theorem c_12_31 : (Nat.beq (cnt 0 12 4 31 4) 254117127071235924 && Nat.beq (cnt 1 12 4 31 4) 3093689813318) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Tight
