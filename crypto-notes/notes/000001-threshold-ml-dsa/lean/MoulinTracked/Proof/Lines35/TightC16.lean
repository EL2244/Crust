import MoulinTracked.Proof.Lines35.TightRun

namespace MoulinTracked.Proof.Lines35.Tight

set_option maxRecDepth 100000

theorem c_12_9 : (Nat.beq (cnt 0 12 4 9 9) 537034712796496603 && Nat.beq (cnt 1 12 4 9 9) 8613248347519) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Tight
