import MoulinTracked.Proof.Lines35.TightRun

namespace MoulinTracked.Proof.Lines35.Tight

set_option maxRecDepth 100000

theorem c_16_18 : (Nat.beq (cnt 0 16 4 18 3) 168372825556177471 && Nat.beq (cnt 1 16 4 18 3) 2732136679103) = true := by
  decide +kernel

theorem c_16_21 : (Nat.beq (cnt 0 16 4 21 1) 76696847669648555 && Nat.beq (cnt 1 16 4 21 1) 1137080775049) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Tight
