import NistP.Arith.Whole.Plan
import NistP.Arith.Hint.Text
import NistP.Cores.Common.Spec
/-!
# P-384 in SVE lanes: elements as eight limbs of 48 bits

The functions take and give the limbs of an element as eight words in a row; what the general registers hold has six words.
-/
namespace NistP.Cores.P384Sve
open Isa NistP.Arith NistP.Arith.Whole NistP.Word Isa.Word
open NistP.Arith.Lanes (noSide)

/-- The largest limb of a product. -/
def most : Int := 2 ^ 48 + 2 ^ 43
def inv255 : Int := 0x101010101010101010101010101010101010101010101010101010101010100fffffffffefefefefefefeff00000000

inductive Kind where
  | limbs (lo hi : Int)   -- eight limbs in this range
  | number                -- six words
  | sign                  -- a byte, 0 or 255, as 0 or 1
  | mask                  -- a word, 0 or all ones, as 0 or 1

def span (a b : Int) : Kind := .limbs (a * most) (b * most)
def tight : Kind := span 0 1
def exact : Kind := .limbs 0 (2 ^ 48 - 1)
/-- Nine times a tight element, or its complement. -/
def turned : Kind := .limbs (-9 * most - 1) (9 * most)
/-- `n t m Q s z`. -/
def state : List Kind := [span (-1) 2, span (-2) 2, span (-2) 3, tight, tight, .number]
/-- `3 x`, `9 n` with its limbs complemented if the sign is set, and the sign. -/
def row : List Kind := [span 0 3, turned, .sign]

def Kind.size : Kind → Nat
  | .limbs .. => 8
  | .number => 6
  | _ => 1

def Kind.add (n : Nat) (d : Side) : Kind → Side
  | .limbs lo hi => { d with words := d.words ++ (List.range 8).map fun i => (n + i, ⟨lo, hi⟩), elems := d.elems ++ [Cores.limbs 48 n 8] }
  | .number => { d with elems := d.elems ++ [Cores.limbs 64 n 6] }
  | .sign => { d with words := d.words ++ [(n, ⟨0, 255⟩)], elems := d.elems ++ [[(n, inv255)]], dvds := d.dvds ++ [(.var n, 255)] }
  | .mask => { d with words := d.words ++ [(n, ⟨-1, 0⟩)], elems := d.elems ++ [[(n, -1)]] }

/-- The side `d` about `n` words, then these elements. -/
def side : List Kind → (n : Nat := 0) → (d : Side := noSide) → Side
  | [], _, d => d
  | k :: r, n, d => side r (n + k.size) (k.add n d)

/-! What has been found (not trusted): functions, certificates, and the ranges of the parts. -/

structure Found where
  fns : Array (String × Option Fn)
  certs : Array Cert
  parts : Array Hint.Job

def Found.read (fns certs parts : String) : Found :=
  ⟨(parseTable fns).toOption.getD #[], ((certs.splitOn "\n").map Cert.ofText).toArray, (Hint.parseJobs parts).toOption.getD #[]⟩

def Found.fn (d : Found) (n : String) : Fn := ((d.fns.find? (·.1 == n)).bind (·.2)).getD default

/-- The parts: products in one lane, sums of limbs, and what the general registers do. -/
def Found.items (d : Found) : Plan :=
  d.parts.toList.zipIdx.map fun e =>
    let c := d.certs.getD e.2 default
    ⟨d.fn e.1.fn, .pure { c with equiv := EquivFind.find params384.p c.prog c.prog.chain }, e.1.spec.inp, e.1.spec.out, []⟩

def vars (b n : Nat) : List Expr := (List.range n).map fun i => .var (b + i)
def lins (b n : Nat) : List Net.Lin := (List.range n).map fun i => .var (b + i)

end NistP.Cores.P384Sve
