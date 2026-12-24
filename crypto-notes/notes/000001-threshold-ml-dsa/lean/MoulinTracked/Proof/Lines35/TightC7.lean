import MoulinTracked.Proof.Lines35.TightRun

namespace MoulinTracked.Proof.Lines35.Tight

set_option maxRecDepth 100000

theorem c_4_18 : (Nat.beq (cnt 0 4 4 18 3) 203404502343862174 && Nat.beq (cnt 1 4 4 18 3) 2723240943302) = true := by
  decide +kernel

theorem c_4_21 : (Nat.beq (cnt 0 4 4 21 1) 77671449711643682 && Nat.beq (cnt 1 4 4 21 1) 933654123609) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines35.Tight
