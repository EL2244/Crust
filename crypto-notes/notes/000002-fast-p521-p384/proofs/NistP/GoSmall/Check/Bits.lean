import Isa.IR
import NistP.GoSmall.Check.Model
/-!
# Word functions whose bits are sums of input bits

Each bit of a node is followed as a sum modulo 2 of a constant and of bits of the inputs (bit `i` of input `k` is variable `64k + i`), or is unknown.
Proofs: `../Words/BitsSound.lean`.
-/
namespace NistP.GoSmall.Bits
open Isa

structure Form where
  c : Bool
  vars : List Nat
  deriving DecidableEq, Repr

def toggle (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: r => if v = w then r else if v < w then v :: w :: r else w :: toggle v r

def Form.xor (a b : Form) : Form := ⟨a.c ^^ b.c, a.vars.foldr toggle b.vars⟩
def Form.not (a : Form) : Form := ⟨!a.c, a.vars⟩
def const (c : Bool) : Form := ⟨c, []⟩
def var (v : Nat) : Form := ⟨false, [v]⟩

abbrev B := Option Form

def bxor : B → B → B
  | some a, some b => some (a.xor b)
  | _, _ => none
def bnot (a : B) : B := a.map Form.not
def band (a b : B) : B :=
  if a = some (const false) ∨ b = some (const false) then some (const false)
  else if a = some (const true) then b else if b = some (const true) then a else if a = b then a else none
def bor (a b : B) : B := bnot (band (bnot a) (bnot b))
def maj : B → B → B → B
  | some a, some b, c => if a = b then some a else if a = b.not then c else
      if c = some a ∨ c = some b.not then some a else if c = some b ∨ c = some a.not then some b else none
  | _, _, _ => none

abbrev Word := List B
def Word.at (a : Word) (i : Nat) : B := a.getD i none
def make (f : Nat → B) : Word := (List.range 64).map f
def word (v : W) : Word := make fun i => some (const (v.getLsbD i))

/-- The bits of a sum, from the lowest on. -/
def ripple : List B → List B → B → List B
  | a :: r, b :: s, c => bxor a (bxor b c) :: ripple r s (maj a b c)
  | _, _, _ => []

def shifted (a : Word) (k : Nat) : Word := make fun i => if i < k then some (const false) else a.at (i - k)

/-- `a` times the low `k` bits of `c`. -/
def times (a : Word) (c : W) : Nat → Word
  | 0 => word 0
  | k + 1 => if c.getLsbD k then ripple (times a c k) (shifted a k) (some (const false)) else times a c k

def atom (e : Array Word) : Atom → Word
  | .c v => word v
  | .n i => e.getD i []

def catBit (e : Array Word) : List Slice → Nat → B
  | [], _ => some (const false)
  | s :: r, i => if i < s.len then (if s.lo + i < 64 then (atom e s.src).at (s.lo + i) else some (const false)) else catBit e r (i - s.len)

def stmt (e : Array Word) : Stmt → List Word
  | .cat l => [make (catBit e l)]
  | .op .xor a b _ => [make fun i => bxor ((atom e a).at i) ((atom e b).at i)]
  | .op .and a b _ => [make fun i => band ((atom e a).at i) ((atom e b).at i)]
  | .op .or a b _ => [make fun i => bor ((atom e a).at i) ((atom e b).at i)]
  | .op .add a b _ => [ripple (atom e a) (atom e b) (some (const false))]
  | .op .sub a b _ => [ripple (atom e a) ((atom e b).map bnot) (some (const true))]
  | .op .mul a (.c v) _ => [times (atom e a) v 64]
  | s => .replicate s.width []

def body (e : Array Word) : List Stmt → Array Word
  | [] => e
  | s :: r => body (e ++ (stmt e s).toArray) r

/-- `f` has `n` results, and bit `i` of result `j` is `want j i`. -/
def gives (f : Fn) (n : Nat) (want : Nat → Nat → Form) : Bool :=
  let e := body ((List.range f.nIn).map fun k => make fun i => some (var (64 * k + i))).toArray f.body
  wfBody f.nIn f.body && f.outs.length == n &&
    (List.range n).all fun j => (List.range 64).all fun i => (atom e (f.outs.getD j (.c 0))).at i == some (want j i)

/-! ## What is wanted -/

/-- Bit `k` of the big-endian number in `n` bytes, one an input. -/
def ofBytes (n k : Nat) : Form := if k / 8 < n then var (64 * (n - 1 - k / 8) + k % 8) else const false

def toBytes (n j i : Nat) : Form := if i < 8 then var (8 * (n - 1 - j) + i) else const false

def digit (s : Shape) (m j i : Nat) : Form :=
  let t := s.first (m + 1) - s.first m - 1
  let top := var (s.columns * (s.first m + t) + j)
  if i = 0 then top.not
  else if i - 1 < t then ((var (s.columns * (s.first m + (i - 1)) + j)).xor top).not else const false

def marked (s : Shape) (z : Bool) (m j i : Nat) : Form := if i = 15 then const z else digit s m j i

end NistP.GoSmall.Bits
