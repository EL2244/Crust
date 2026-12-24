import Moulin.Heard
import Moulin.RedDef
import Model.PH.Plea
/-! The reduction for the statement on disputes. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Spec
noncomputable section
variable (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com)
def pleaOf (o : Plea) : Party × Y × Hear × Fin 128 :=
  (party o.1, yAt o.2.1.nat 0, (hearRead (W o.1.1) o.1.2 o.2.1.nat).getD .row, Fin.ofNat 128 o.2.2)
def advN (U : Setup) (A : Prog (Cmd XQ) Threshold.Ans Plea) : RAdv K (Party × Y × Hear × Fin 128) := fun E =>
  .coin Orc.padLaw fun pad => (A.via (red code room W U E pad) .init).map fun r => pleaOf W r.1
def reduceN (A : Prog (Cmd XQ) Threshold.Ans Plea) (n k r g : Nat) : KemAdv :=
  let U := setupOf W
  kemProg codec (rprog U (Lim.cap ⟨n, k, r, g⟩) n false (Borne U) (fun E => (advN code room W U A E).bind (plead U)) asSaid)
end
end Threshold.Moulin
