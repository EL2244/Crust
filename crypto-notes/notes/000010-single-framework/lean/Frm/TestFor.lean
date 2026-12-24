import Frm.RunFor
import Frm.InvCurve
import Frm.SigCurve
import Frm.SelDef
import Base.Tests
/-! Tests of the error against one distinguisher, of constants and of the search for a counter. -/
namespace Frm.Test
open Skel Comp Comp.Tests Arith

theorem realizesAt_sides :
    let D : Prog (Nat ⊕ Nat) (Nat ⊕ Nat) Bool := .ask (.inl 0) fun a => .ret (a == .inl 1)
    RealizesAt D (1 / 2) count simu shaky ∧ ¬ RealizesAt D (1 / 3) count simu shaky ∧ RealizesAt D 0 shaky simu count ∧
      RealizesAt (.ask (.inr 0) fun a => .ret (a == .inr 7)) 0 shaky (Simu.id _ _) shaky ∧
      ¬ RealizesAt (.ask (.inr 0) fun a => .ret (a == .inr 7)) (1 / 3) shaky simu shaky := by
  unfold RealizesAt; decide +kernel

open Standards.Sp800186 in
/-- The values of the sizes in the bound for ECDSA, of which the first annuls the base point. -/
theorem curve_sizes : Inv.p256 = (nP256, 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1) ∧ Inv.secp256k1 = (nK256, 2 ^ 256 - 2 ^ 32 - 977) ∧
    P256.mul nP256 (some P256.G) = none ∧ secp256k1.mul nK256 (some secp256k1.G) = none := by
  rw [Vec.p256_mul, Vec.k256_mul]; decide +kernel

/-- The search tries the counters from c on, stops at the first admissible answer and gives up after j tries. -/
theorem search_values :
    let S : Pre.Sel Unit Unit Nat Unit Nat Nat Nat Nat :=
      { v0 := 0, gen := .zero, pub := fun _ => (), pre := fun _ => .zero, first := fun _ => true, pt := fun _ _ _ m c => m + c,
        adm := fun y => if y % 2 = 0 then some (y / 2) else none, rev := fun _ _ => true, bound := 0 }
    let τ : Table Nat Nat := [(10, 1), (11, 3), (12, 8), (13, 4), (14, 5)]
    ([(2, 0), (3, 0), (9, 0), (1, 2), (1, 3), (1, 4), (0, 2)].map fun x => det τ (S.search () () (fun _ => 0) 10 x.1 x.2)) =
      [some none, some (some 4), some (some 4), some (some 4), some (some 2), some none, some none] := by
  simp +decide [Pre.Sel.search, det, look]

end Frm.Test
