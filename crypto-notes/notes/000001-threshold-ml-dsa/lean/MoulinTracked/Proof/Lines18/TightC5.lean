import MoulinTracked.Proof.Lines18.TightRun

namespace MoulinTracked.Proof.Lines18.Tight

set_option maxRecDepth 100000

theorem c_11_0 : (Nat.beq (cnt 0 11 1 0 11) 89120904427102328 && Nat.beq (cnt 1 11 1 0 11) 916348290113) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines18.Tight
