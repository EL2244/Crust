import NistP.Word.Norm
/-!
# Replacing the definitions of nodes

`plainOf f front g groups`: if `g` computes the nodes `front` of `f` (shown by cases), the function that takes
them from `g` and goes on as `f` equals `f`.  This turns constant-time table lookups into plain selections.
-/
namespace NistP.Word
open Isa Isa.Sym

def _root_.Isa.Fn.withOuts (f : Fn) (front : List Nat) : Fn := ⟨f.nIn, f.body, front.map .n⟩

def setFront (e : SEnv) : List Nat → List SV → SEnv
  | i :: r, v :: l => setFront (e.set i v) r l
  | _, _ => e

def deadStop (stop : Trie Unit) : List (Nat × Stmt) → Trie Unit → List Bool → List Bool
  | [], _, acc => acc
  | (i, s) :: r, live, acc =>
    bif anyLive live i s.width && !(stop.get i).isSome then deadStop stop r (markAtoms live s.atoms) (false :: acc)
    else deadStop stop r live (true :: acc)

def substFn (f : Fn) (front : List Nat) (g : Fn) : Option Fn :=
  let args := (idArgs f.nIn).map ofSlices
  let r := symFn false keepCall g (deadOf g) args (Bld.init f.nIn)
  let dead := deadStop (markAtoms .nil (front.map .n)) (numbered f.body f.nIn []) (markAtoms .nil f.outs) []
  let t := symBody false keepCall f.body dead f.nIn (setFront (SEnv.setAll .nil 0 f.nIn args) front r.1) r.2
  match toAtoms (f.outs.map t.1.atom) t.2 with
  | none => none
  | some (outs, b) =>
    bif wfBody f.nIn f.body && finish b && (idArgs f.nIn).all (·.lt f.nIn) then flatten .nil 0 ⟨f.nIn, b.body, outs⟩ else none

def plainOf (f : Fn) (front : List Nat) (g : Fn) (groups : List (List Bits × List Nat)) : Option Fn :=
  bif Nat.beq f.nIn g.nIn && sameByCases (f.withOuts front) g groups then substFn f front g else none

/-- The arguments `0 .. k-1`, those named in `l` cut to the number of bits given there. -/
def narrowArgs (k : Nat) (l : List (Nat × Nat)) : List Arg :=
  (List.range k).map fun i => [⟨.n i, 0, (l.lookup i).getD 64⟩]

/-- `g` for inputs of which those named in `l` are short. -/
def narrow (g : Fn) (l : List (Nat × Nat)) : Option Fn :=
  match normAt false .nil 0 g g.nIn (narrowArgs g.nIn l) with
  | none => none
  | some h => flatten .nil 0 h

end NistP.Word
