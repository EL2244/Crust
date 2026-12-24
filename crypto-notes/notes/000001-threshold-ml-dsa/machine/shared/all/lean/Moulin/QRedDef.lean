import Moulin.QDef
import Moulin.RedDef
import Model.S2.SpareS
/-! The reductions of the theorem on superposition queries. -/
namespace Threshold.Moulin
open Skel Skel.Q E2E E2E.RO E2E.Fig E2E.QM Classical
noncomputable def reduceQ (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (G : Reg XQ Y) (W : Num → Com)
    (A : QAdv G) (n k r g : Nat) : QRed :=
  let U := setupOf W; let cap := Lim.cap ⟨n, k, r, g⟩; let B := advQ code room W U A
  let F := fun t t' => forgerQ (wide U cap) cap a1025 false (S2.Sp.simE codec U cap ⟨n, k, r⟩ t t' false B) (forged (Signed (wide U cap)))
  { X := RCall, X' := S2.Sp.IX K, V := Big, l := MM.univ Big, v := big0, v' := Classical.ofNonempty, R := (reg2 G).toReg
    dist := fun t t' => mlweQ (F t t'), solve := fun t t' => stmQ (F t t')
    kem := S2.kemProg2 (Borne U) codec U cap ⟨n, k, r⟩ false B (rforged (RSigned U)) }
end Threshold.Moulin
