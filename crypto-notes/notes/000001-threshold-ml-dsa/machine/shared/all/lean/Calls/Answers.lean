import Calls.Base
/-! Octet strings, the answers of a call (an oracle answer or a list of events), and a test for the fault event. -/
namespace Threshold
open Skel
open E2E (Y bytesOf upd)

abbrev Octets := List (Fin 256)
def Octets.nat (x : Octets) : Bytes := x.map (·.val)
inductive Ans where
  | y (y : Y)
  | seen (l : List (Ev Bytes))

def Ev.isFault {σ : Type} : Ev σ → Bool | .fault => true | _ => false

end Threshold
