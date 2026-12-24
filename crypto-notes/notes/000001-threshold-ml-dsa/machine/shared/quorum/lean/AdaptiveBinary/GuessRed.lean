import AdaptiveBinary.Guess
import AdaptiveBinary.Wrap
import Adaptive.GuessRed
/-! The reductions for machine code: those for the program, on the wrapped adversary. -/
namespace Threshold.Moulin.Guess
open Skel Skel.Q Processor On
open E2E (Y)
noncomputable section
variable {ι : Type} (tr : ι → Entry → Processor.Place → List Nat → Tr) (code : Entry → Lang.Proc) (room : E2E.Setup → E2E.Head → Nat → Nat → Prop)
def reduceOn (W : Num → Com) (β : Sets) (A : Adv (CmdOn ι)) := Guess.reduce (fun e => opened (code e)) room W β (wrapL (answer tr) A)
def reduceOnT (W : Num → Com) (K : Clock) (β : Sets) (A : Adv (TimedOn ι)) :=
  Guess.reduceT (fun e => opened (code e)) room W K β (wrapL (answerT tr) A)
def reduceOnQ (R : Reg XQ Y) (W : Num → Com) (β : Sets) (A : QAdv R (CmdOn ι)) :=
  Guess.reduceQ (fun e => opened (code e)) room R W β (wrapLQ (answer tr) A)
def reduceOnTQ (R : Reg XQ Y) (W : Num → Com) (K : Clock) (β : Sets) (A : QAdv R (TimedOn ι)) :=
  Guess.reduceTQ (fun e => opened (code e)) room R W K β (wrapLQ (answerT tr) A)
end
end Threshold.Moulin.Guess
