import NistP.Word.Embed
import Isa.Word.Text
import NistP.Cert.Inv.Specs
/-!
# Parts of inversions: what the checks of all forms have in common
-/
namespace NistP.Cert.Inv
open Isa

/-- `h'` is `h` with further statements and outputs. -/
def Extends (h h' : Fn) : Bool :=
  h.wf && h'.wf && h'.nIn == h.nIn && h'.body.take h.body.length == h.body && h'.outs.take h.outs.length == h.outs

def nodesTo (s k : Nat) : List Atom := (List.range k).map fun i => .n (s + i)

/-- One call of function number `f` with `k` arguments and `k` results. -/
def callFn (f k : Nat) : Fn := ⟨k, [.app f (nodesTo 0 k) k], nodesTo k k⟩

def atomAt (l : List Atom) (i : Nat) : Atom := l.getD i (.c 0)

/-- The limbs of a constant. -/
def constLimbs (n : Nat) (v : Int) : List Atom :=
  (List.range n).map fun i => .c (BitVec.ofInt 64 (if i + 1 < n then v / 2 ^ (60 * i) % 2 ^ 60 else v / 2 ^ (60 * i)))

end NistP.Cert.Inv
