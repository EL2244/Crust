import Proof.Left.Check
import Proof.Top.Words
/-! # Which results of the Keccak routines depend on which inputs -/
namespace PQ.Left
open PQ.Keccak PQ.Top

/-- The masks of strings of the given sizes as one mask. -/
def joinMasks : List Nat → List Nat → Nat
  | n :: l, h :: r => h % 2 ^ n ||| joinMasks l r <<< n
  | _, _ => 0

def cutMask : List Nat → Nat → List Nat
  | [], _ => []
  | n :: l, h => h % 2 ^ n :: cutMask l (h >>> (8 * ((n + 7) / 8)))

/-- Eight bits for each word. -/
def wordsMask : List Bool → Nat
  | [] => 0
  | b :: l => (bif b then 255 else 0) ||| wordsMask l <<< 8

def loud (h start n : Nat) : Bool := !Nat.beq (bits h (8 * start) (8 * n)) 0

def placesMask (l : List Nat) : Nat := l.foldr (fun p h => 255 <<< (8 * p) ||| h) 0

/-- Slot j may differ after it has absorbed its blocks. -/
def slotLoud (q : Pool) (r count h j : Nat) : Bool :=
  !Nat.beq (h &&& placesMask (q.places j)) 0 || Nat.blt j 2 && loud h (q.size + r * (count * j)) (r * count)

/-- The pool after the call, at the given positions, and then `len` words for each slot. -/
def poolFlow (q : Pool) (r n count : Nat) (places : List Nat) (len : Nat) (h : Nat) : Nat :=
  let l := (List.range n).map fun j => (j, slotLoud q r count h j)
  let pool := l.foldr (fun x a => bif x.2 then placesMask (q.places x.1) ||| a else a) (l.foldr (fun x a => without a (placesMask (q.places x.1))) h)
  wordsMask (places.map fun p => loud pool p 1) |||
    l.foldr (fun x a => (bif x.2 then ones (8 * len) else 0) ||| a <<< (8 * len)) 0 <<< (8 * places.length)

def seedFlow (w a mask h : Nat) : Nat :=
  wordsMask ((List.range (25 * w)).map fun p => bif mask.testBit (p % w) then
    (bif Nat.blt (p / w) a then loud h (25 * w + 1 + p / w) 1 else Nat.beq (p / w) a && loud h (25 * w + 1 + a + p % w) 1) else loud h p 1)

def commonFlow (c : Common) (g : Sig) : Flow := fun h known =>
  let x := joinMasks g.inSizes h
  (match c with
    | .run q n lost count step => bif Nat.blt 0 count then some (poolFlow q 17 n count (q.without lost) ((step * (count - 1) + 168) / 8) x) else none
    | .skip q n _ _ count step => bif Nat.blt 0 count then some (poolFlow q 17 n count (q.without []) ((step * (count - 1) + 168) / 8) x) else none
    | .chain q n lost count => some (poolFlow q 17 n count (q.without lost) 8 x)
    | .one a64 r count => some (poolFlow (lone a64) r 1 count (List.range 25) 0 x)
    | .seed w a => (known.getD 1 none).bind fun v => ([0, 72, 136, 168].find? fun rate => Nat.beq (maskWord rate (v % 256)).toNat v).bind fun _ =>
        bif Nat.blt (v % 256) (2 ^ w) && Nat.beq (h.getD 1 0) 0 then some (seedFlow w a (v % 256) x) else none
    | .wipe .. => some 0
    | _ => none).map (cutMask g.outSizes)

/-- The results after those of `g` depend only on the inputs after those of `g`. -/
def tailFlow (g : Sig) (more : List Nat) : Flow := fun h _ =>
  some (g.outSizes.map ones ++ more.map fun n => bif (h.drop g.inSizes.length).all (Nat.beq · 0) then 0 else ones n)

def noFlow : Flow := fun _ _ => none

end PQ.Left
