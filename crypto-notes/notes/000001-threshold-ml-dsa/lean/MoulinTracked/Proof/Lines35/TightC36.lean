import MoulinTracked.Proof.Lines35.TightRun

namespace MoulinTracked.Proof.Lines35.Tight

set_option maxRecDepth 100000

theorem c_26_31 : (Nat.beq (cnt 0 26 4 31 4) 263893842859904152 && Nat.beq (cnt 1 26 4 31 4) 3942657986458) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Tight
