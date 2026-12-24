import MoulinTracked.Proof.Lines35.TightRun

namespace MoulinTracked.Proof.Lines35.Tight

set_option maxRecDepth 100000

theorem c_8_22 : (Nat.beq (cnt 0 8 4 22 9) 572652363518354589 && Nat.beq (cnt 1 8 4 22 9) 7372731275279) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Tight
