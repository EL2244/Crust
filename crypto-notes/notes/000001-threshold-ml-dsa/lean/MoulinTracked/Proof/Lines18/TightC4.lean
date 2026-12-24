import MoulinTracked.Proof.Lines18.TightRun

namespace MoulinTracked.Proof.Lines18.Tight

set_option maxRecDepth 100000

theorem c_0_11 : (Nat.beq (cnt 0 0 11 11 1) 89120904427102328 && Nat.beq (cnt 1 0 11 11 1) 916348290113) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines18.Tight
