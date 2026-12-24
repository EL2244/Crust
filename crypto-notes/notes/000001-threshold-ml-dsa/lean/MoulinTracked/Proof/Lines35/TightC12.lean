import MoulinTracked.Proof.Lines35.TightRun

namespace MoulinTracked.Proof.Lines35.Tight

set_option maxRecDepth 100000

theorem c_8_18 : (Nat.beq (cnt 0 8 4 18 3) 201994200408177402 && Nat.beq (cnt 1 8 4 18 3) 2886644023884) = true := by
  decide +kernel

theorem c_8_21 : (Nat.beq (cnt 0 8 4 21 1) 77258623111482367 && Nat.beq (cnt 1 8 4 21 1) 992960464041) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Tight
