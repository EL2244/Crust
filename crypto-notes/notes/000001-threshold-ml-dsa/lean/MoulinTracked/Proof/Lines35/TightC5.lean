import MoulinTracked.Proof.Lines35.TightRun

namespace MoulinTracked.Proof.Lines35.Tight

set_option maxRecDepth 100000

theorem c_4_0 : (Nat.beq (cnt 0 4 4 0 9) 530787048844265067 && Nat.beq (cnt 1 4 4 0 9) 8588145735746) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Tight
