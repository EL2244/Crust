import Moulin.ClockQ
import Moulin.TDef
import Moulin.QDef
import Model.S2.SpareS
import Model.S2.Clock
/-! The reductions for the game with a clock and superposition queries. -/
namespace Threshold.Moulin
open Skel Skel.Q E2E E2E.RO E2E.Fig E2E.QM Classical
noncomputable section
/-- The same algorithm on the registers with two oracles. A call in superposition takes three steps. -/
def threefold (E : Env) (pad : Orc.Pad) {G : Reg XQ Y} {Q A α : Type} : QP G Q A α → QP2 (reg2 G) Q A α
  | .ret o => .ret o
  | .ask c k => .ask c fun a => threefold E pad (k a)
  | .coin d k => .coin d fun b => threefold E pad (k b)
  | .meas I k => .meas ⟨I.l, I.M, I.le⟩ fun o => threefold E pad (k o)
  | .qry _ k => .meas (envIns E pad G) fun _ => .qry [] (.qry' [] (threefold E pad k))
variable (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) {G : Reg XQ Y}
def advTQ (W : Num → Com) (U : Setup) (C : Clock) (A : QP G (Timed XQ) Threshold.Ans Forgery) : S2.CAdv2 (reg2 G) (Key × Bytes × Bytes) := fun E =>
  .coin Orc.padLaw fun pad => ((threefold E pad A).via (redT code room W U C E pad) (.init, {})).map fun r => forgery r.1 r.2.1
def reduceTQ (G : Reg XQ Y) (W : Num → Com) (C : Clock) (A : QP G (Timed XQ) Threshold.Ans Forgery) (n k r g : Nat) : QRed :=
  let U := setupOf W; let cap := Lim.cap ⟨n, k, r, g⟩; let B := S2.timed2 C.model (advTQ code room W U C A)
  let F := fun t t' => forgerQ (wide U cap) cap a1025 false (S2.Sp.simE codec U cap ⟨n, k, r⟩ t t' false (S2.less B)) (forged (Signed (wide U cap)))
  { X := RCall, X' := S2.Sp.IX K, V := Big, l := MM.univ Big, v := big0, v' := Classical.ofNonempty, R := (reg2 G).toReg
    dist := fun t t' => mlweQ (F t t'), solve := fun t t' => stmQ (F t t')
    kem := S2.kemProg2 (fun _ => True) codec U cap ⟨n, k, r⟩ false B (either C.model U) }
end
end Threshold.Moulin
