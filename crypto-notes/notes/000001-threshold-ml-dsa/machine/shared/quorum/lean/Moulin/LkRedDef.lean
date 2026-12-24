import Moulin.Locked
import Moulin.RedDef
import Model.PH.Shut
/-! The reduction for the statement on encrypted shares of responses. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Spec
noncomputable section
variable (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com)
def advL (U : Setup) (A : Prog (Cmd XQ) Threshold.Ans (List Try)) : RAdv K Unit := fun E =>
  .coin Orc.padLaw fun pad => (A.via (red code room W U E pad) .init).map fun _ => ()
def reduceL (A : Prog (Cmd XQ) Threshold.Ans (List Try)) (n k r g : Nat) : KemAdv :=
  let U := setupOf W
  kemProg codec (rprog U (Lim.cap ⟨n, k, r, g⟩) n false (Borne U) (advL code room W U A) (rlock U))
end
end Threshold.Moulin
