import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Moulin.Proof.Signer.U.GSpec
import MoulinUnaided.Layout.Join
import MoulinUnaided.Proof.Majority.Field
noncomputable section
namespace Moulin.Proof.Real.Firm
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (draws)
open Moulin.Proof.FirmUp (Book Plea taken lastU)
open Common (Layer Gains Nothing Sends)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

def Sent (s : State G) (u : Run G) (a : Request G) : Prop :=
  s.Tagged u.parties a.run a.start ∧ s.Tagged u.parties a.run a.seen.tail ∧ s.Tagged u.parties a.run a.seen
def adds : Ask G → State G → Book → Book
  | .up ⟨.turn c (.two y), _⟩, s, l => match s.led c with
    | some (u, a) => match a.attempts with
      | .two ts => l ++ taken c u a ts y
      | _ => l
    | none => l
  | .up ⟨.turn c (.four _), _⟩, s, l => match s.led c with
    | some (u, a) => match a.attempts with
      | .four ts => if Sent s u a then l.map fun e => if e.c = c ∧ (ts e.i).isSome then { e with counted := true } else e else l
      | _ => l
    | none => l
  | _, _, l => l

end Moulin.Proof.Real.Firm
