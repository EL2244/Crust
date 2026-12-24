import NistP.Arith.Spec
import NistP.Scalar.Schedule
/-!
# Indices made of bits of a long number

`withBits h cats` extends the function `h`, whose results are the words of a number, by concatenations of slices of
these words.
-/
namespace NistP.Cores
open Isa NistP.Arith NistP.Sched

/-- The number with the given little-endian words. -/
def wordsNat : List W → Nat
  | [] => 0
  | w :: r => w.toNat + 2 ^ 64 * wordsNat r

/-- The number whose binary digits are the named bits of `x`, the lowest first. -/
def bitsNum (x : Nat) : List Sel → Nat
  | [] => 0
  | s :: r => (s.eval x).toNat + 2 * bitsNum x r

def sliceSels (words : List Atom) (s : Slice) : Option (List Sel) :=
  match s.src with
  | .c v => some ((List.range s.len).map fun j => if v.toNat.testBit (s.lo + j) then .one else .zero)
  | a =>
    let i := words.idxOf a
    if words[i]? = some a ∧ s.lo + s.len ≤ 64 then some ((List.range s.len).map fun j => .bit (64 * i + s.lo + j)) else none

def catSels (words : List Atom) : List Slice → Option (List Sel)
  | [] => some []
  | s :: r => (sliceSels words s).bind fun a => (catSels words r).map (a ++ ·)

def bodyLen : List Stmt → Nat
  | [] => 0
  | s :: r => s.width + bodyLen r

def withBits (h : Fn) (cats : List (List Slice)) : Fn :=
  ⟨h.nIn, h.body ++ cats.map .cat, (List.range cats.length).map fun j => .n (h.nIn + bodyLen h.body + j)⟩

def bitsOk (h : Fn) (cats : List (List Slice)) (specs : List (List Sel)) : Bool :=
  wfBody h.nIn (withBits h cats).body && wfBody h.nIn h.body && h.outs.all (·.lt (h.nIn + bodyLen h.body)) &&
    cats.map (catSels h.outs) == specs.map some && (specs.all (·.length ≤ 64) && specs.length ≤ vbase)

/-- One element for each index. -/
def indexSide (specs : List (List Sel)) : Side :=
  { words := specs.zipIdx.map fun e => (e.2, ⟨0, 2 ^ e.1.length - 1⟩)
    sums := []
    elems := (List.range specs.length).map fun j => [(j, 1)] }

end NistP.Cores
