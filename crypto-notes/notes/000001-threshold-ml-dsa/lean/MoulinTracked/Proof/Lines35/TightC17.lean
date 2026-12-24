import MoulinTracked.Proof.Lines35.TightRun

namespace MoulinTracked.Proof.Lines35.Tight

set_option maxRecDepth 100000

theorem c_12_18 : (Nat.beq (cnt 0 12 4 18 3) 201009167746839890 && Nat.beq (cnt 1 12 4 18 3) 3074954195841) = true := by
  decide +kernel

theorem c_12_21 : (Nat.beq (cnt 0 12 4 21 1) 77150990422107409 && Nat.beq (cnt 1 12 4 21 1) 1042279895443) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Tight
