import Small.Bridge.Runs
import Small.Stmt
import Processor.Stmt
/-! The leakage on the processor model, from the leakage of the small machine. -/
namespace Small.Bridge.Lift
open Threshold Threshold.Processor Lang Sim

def place (V : View) (P : Processor.Place) : Small.Place := ⟨P.code, P.io, P.work, P.arr, P.caller, P.back, regs V P.regs⟩
/-- The operation at byte k of the binary. -/
def op (T : Small.Target) (image : Array Nat) (k : Nat) : Option Mop := (T.decode (Small.load image k T.span)).map (·.1)
/-- f on all leakage that a transducer puts. -/
def after (f : List Nat → List Nat) : Tr → Tr
  | .done => .done
  | .put l k => .put (f l) (after f k)
  | .get k => .get fun x => after f (k x)
variable (V : View) (ops : Nat → Option Mop)
def shows {ε : Type} (F : ε → Small.Place → List Nat → Tr) (e : ε) (P : Processor.Place) (lens : List Nat) : Tr :=
  after (lifted V ops P.code) (F e (place V P) lens)
/-- The place in the binary of the function d, which shows n words. -/
def hook (hooks : List (Nat × Dom × Nat)) (d : Dom) (n : Nat) : Nat := (hooks.find? fun h => h.2.1 = d ∧ 2 * h.2.2 + 7 = n).elim 0 (·.1)
def hashes (hooks : List (Nat × Dom × Nat)) (G : Dom → List Nat → List (List Nat)) (d : Dom) (l : List Nat) : List (List Nat) :=
  (G d l).map (lifted V ops (l.headD 0 - hook hooks d l.length))
def permutes (k : Nat) (G : List Nat → List (List Nat)) (l : List Nat) : List (List Nat) := (G l).map (lifted V ops (l.headD 0 - k))

end Small.Bridge.Lift
