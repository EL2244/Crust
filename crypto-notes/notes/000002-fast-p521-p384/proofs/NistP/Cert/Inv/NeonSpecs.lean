import NistP.Cert.Inv.NeonDefs
import NistP.Cert.Inv.Specs
import NistP.Arith.CertData
import NistP.Spec.Params
/-! # What the long parts of the inversion in NEON lanes compute -/
namespace NistP.Cert.Inv.Neon
open Isa NistP.Arith

def upTo (i : Nat) (b : Int) : Nat × Rng := (i, ⟨0, b - 1⟩)
def size (i : Nat) (b : Int) : Nat × Rng := (i, ⟨-b, b⟩)

/-- `n` limbs of 30 bits, the last one signed. -/
def limbRanges30 (s n : Nat) (top : Int) : Ranges := (List.range (n - 1)).map (fun i => upTo (s + i) (2 ^ 30)) ++ [size (s + (n - 1)) top]

/-- Bound on the top limb of a number of size at most `32 m`. -/
def Shape.top (p : Shape) : Int := 32 * p.m / 2 ^ (30 * (p.n - 1)) + 1

def pair (i j : Nat) : Fe := [(i, 1), (j, 2 ^ 30)]

/-- A side, its function, and what it computes modulo `m`. -/
structure Part where
  m : Nat
  inp : Side
  out : Side
  fn : Fn
  prog : Slp
  lanes : Bool := true

def Shape.rowsIn (p : Shape) : Side :=
  side ([upTo 0 (2 ^ 30), upTo 1 (2 ^ 30), size 2 (2 ^ 30), size 3 (2 ^ 30), upTo 4 (2 ^ 30), upTo 5 (2 ^ 30), size 6 (2 ^ 30), size 7 (2 ^ 30)] ++
      limbRanges30 8 p.n p.top ++ limbRanges30 (8 + p.n) p.n p.top) []
    [pair 0 2, pair 1 3, pair 4 6, pair 5 7, limbs 30 8 p.n 1, limbs 30 (8 + p.n) p.n 1]

def extras (i : Nat) : Ranges := [(i, ⟨-2 ^ 63, 2 ^ 63 - 1⟩), upTo (i + 1) (2 ^ 30), upTo (i + 2) (2 ^ 30), upTo (i + 3) (2 ^ 30), upTo (i + 4) (2 ^ 30)]

def Shape.row (p : Shape) (s i : Nat) : Fe := (i + 1, 1) :: (i + 2, 2 ^ 30) :: (i + 3, -p.m) :: (i + 4, -p.m * 2 ^ 30) :: limbs 30 s p.n (2 ^ 60)

/-- The rows exactly: the results times 2^60 and what is dropped, less the multiple of the modulus. -/
def Shape.rows (p : Shape) (f : Fn) : Part where
  m := 0
  inp := p.rowsIn
  out := { side (limbRanges30 0 p.n (2 ^ 34) ++ limbRanges30 p.n p.n (2 ^ 34) ++ extras (2 * p.n) ++ extras (2 * p.n + 5)) []
      [p.row 0 (2 * p.n), p.row p.n (2 * p.n + 5)] with
    dvds := [(.sub (.var (2 * p.n)) (.var 1), 2 ^ 30), (.sub (.var (2 * p.n + 5)) (.var (p.n + 1)), 2 ^ 30)] }
  fn := f
  prog := ⟨6, [comb 0 4 2 5, comb 1 4 3 5], [6, 7]⟩

def Shape.fg (p : Shape) : Fn := update p.n [] 1
def Shape.de (p : Shape) : Fn := update p.n p.digits (negInv p.m 30)

def Shape.rowsZero (p : Shape) : Part where
  m := 2 ^ 30
  inp := { p.rowsIn with elems := [] }
  out := side ([1, 2, 6, 7].map fun j => upTo (2 * p.n + j) (2 ^ 30)) [] ([1, 2, 6, 7].map fun j => [(2 * p.n + j, 1)])
  fn := p.de
  prog := ⟨0, List.replicate 4 (.const 0), [0, 1, 2, 3]⟩

def Shape.enters (p : Shape) : Part where
  m := 0
  inp := side (if p.bits % 64 = 0 then [] else [upTo (p.w - 1) (p.m / 2 ^ (64 * (p.w - 1)) + 1)]) [] [limbs 64 0 p.w 1]
  out := side ((List.range p.n).map (upTo · (2 ^ 30)) ++ [upTo p.n (2 ^ 32)]) [([(p.n, 1), (0, -4)], ⟨0, 0⟩)] [limbs 30 0 p.n 1]
  fn := enter p
  prog := ⟨1, [], [0]⟩

def Shape.lastIn (p : Shape) : Side :=
  { side ([size 0 1, upTo 1 (2 ^ 30), size 2 (2 ^ 30), upTo 3 (2 ^ 30), size 4 (2 ^ 30)] ++ limbRanges30 5 p.n p.top ++ limbRanges30 (5 + p.n) p.n p.top) []
      [[(0, 1)], pair 1 2, pair 3 4, limbs 30 5 p.n 1, limbs 30 (5 + p.n) p.n 1] with
    rels := (List.range (p.n - 1)).map fun i =>
      (.mul (.var 0) (comb 2 (5 + i) 4 (5 + p.n + i)), ⟨-(2 ^ 30 + 2) * 2 ^ 30, (2 ^ 30 + 2) * 2 ^ 30⟩) }

/-- The last row, with `32 m` added. -/
def Shape.lasts (p : Shape) : Part where
  m := 0
  inp := p.lastIn
  out := side [size (p.last - 1) (2 ^ 50), upTo p.last (2 ^ 60), upTo (p.last + 1) (2 ^ 30), upTo (p.last + 2) (2 ^ 30)] []
    [(p.last, 1) :: (p.last + 1, -p.m) :: (p.last + 2, -p.m * 2 ^ 30) :: limbs 60 0 p.last (2 ^ 60)]
  fn := lastRow p
  prog := ⟨5, [.add (.mul (.var 0) (comb 1 3 2 4)) (.const (2 ^ 65 * p.m))], [5]⟩

def Shape.lastZero (p : Shape) : Part where
  m := 2 ^ 60
  inp := { p.lastIn with elems := [] }
  out := side [upTo p.last (2 ^ 60)] [] [[(p.last, 1)]]
  fn := lastRow p
  prog := ⟨0, [.const 0], [0]⟩

def Shape.folds (p : Shape) : Part where
  m := p.m
  inp := side [upTo (p.last - 1) (2 ^ (p.cut + 6))] [] [limbs 60 0 p.last 1]
  out := side [] [(limbs 64 0 p.full 1, ⟨0, 2 * p.m - 1⟩)] [limbs 64 0 p.full 1]
  fn := fold p
  prog := ⟨1, [], [0]⟩
  lanes := false

def Shape.pluses (p : Shape) : Part where
  m := 0
  inp := side [upTo (p.full - 1) (2 * p.m / 2 ^ (64 * (p.full - 1)) + 1)] [] [limbs 64 0 p.full 1]
  out := side [] [] [limbs 64 0 p.full 1]
  fn := plus p
  prog := ⟨1, [.add (.var 0) (.const p.delta)], [1]⟩

def Shape.parts (p : Shape) : List Part := [p.rows p.fg, p.rows p.de, p.rowsZero, p.enters, p.lasts, p.lastZero, p.folds, p.pluses]

def words (n : Nat) : List (Nat × Lanes.Part) := (List.range n).map (·, .word)

def Part.spec (t : Part) : Spec := ⟨t.m, t.inp, t.out, t.prog⟩

def Part.lifted (t : Part) : Option Fn := if t.lanes then Lanes.lift t.fn (words t.fn.nIn) (words t.fn.outs.length) else some t.fn

def Part.check (t : Part) (c : Cert) : Bool :=
  t.lifted.any fun f => Arith.check t.spec [] f c.cmds c.final

def p384 : Shape := ⟨params384.p, 384, 17⟩
def n384 : Shape := ⟨params384.n, 384, 17⟩
def p521 : Shape := ⟨params521.p, 521, 23⟩
def n521 : Shape := ⟨params521.n, 521, 23⟩

end NistP.Cert.Inv.Neon
