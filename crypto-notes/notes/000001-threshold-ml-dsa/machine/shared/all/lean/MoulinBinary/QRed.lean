import MoulinBinary.Red
import MoulinBinary.QStmt
import Moulin.QRedDef
/-! The same wrapper around a quantum adversary. -/
namespace Threshold.Moulin.On
open Skel Skel.Q Processor
open E2E (Y)

variable {ι : Type} (tr : ι → Entry → Processor.Place → List Nat → Tr)
def wrapQ {G : Reg XQ Y} : QP G (CmdOn ι) Ans Forgery → QAdv G
  | .ret o => .ret o
  | .ask c k => .ask c.1 fun a => (answer tr c a).elim (.ret default) fun a => wrapQ (k a)
  | .coin d k => .coin d fun b => wrapQ (k b)
  | .meas I k => .meas I fun o => wrapQ (k o)
  | .qry u k => .qry u (wrapQ k)
noncomputable def reduceQ (code : Entry → Lang.Proc) (room : E2E.Setup → E2E.Head → Nat → Nat → Prop) (G : Reg XQ Y) (W : Num → Com)
    (A : QP G (CmdOn ι) Ans Forgery) : (n k r g : Nat) → QRed := Moulin.reduceQ (fun e => opened (code e)) room G W (wrapQ tr A)

end Threshold.Moulin.On
