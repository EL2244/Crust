import NistP.Arith.NetSound
import NistP.Formulas.Repr
import NistP.Spec.P384
import NistP.Spec.P521
/-!
# What the scalar-multiplication routines compute

A core takes the scalar as `W` words of 64 bits (and the point as two canonical elements of `W` limbs) and gives
a point in Jacobian (or XYZZ) coordinates with loose limbs.
-/
namespace NistP.Cores
open Isa NistP.Arith

/-- The limbs of a field element: their number, the radix `2 ^ radix`, upper bounds of canonical and of loose limbs. -/
structure Format where
  W : Nat
  radix : Nat
  canon : List Int
  loose : List Int

def fmt521 : Format :=
  ⟨9, 58, List.replicate 8 (2 ^ 58 - 1) ++ [2 ^ 57 - 1], List.replicate 8 (8 * (2 ^ 58 + 2 ^ 16)) ++ [8 * (2 ^ 57 + 2 ^ 16)]⟩
def fmt384 : Format := ⟨6, 64, List.replicate 6 (2 ^ 64 - 1), List.replicate 6 (2 ^ 64 - 1)⟩

/-- `n` words from index `s` on with the weights `2 ^ (k i)`. -/
def limbs (k s n : Nat) : Fe := (List.range n).map fun i => (s + i, 2 ^ (k * i))

def upTo (s : Nat) (b : List Int) : Ranges := b.zipIdx.map fun e => (s + e.2, ⟨0, e.1⟩)

/-- The scalar, `1 ≤ k < n`. -/
def baseIn (n : Nat) (f : Format) : Side :=
  { words := [], sums := [(limbs 64 0 f.W, ⟨1, n - 1⟩)], elems := [limbs 64 0 f.W] }

/-- The scalar and two canonical coordinates. -/
def mulIn (p n : Nat) (f : Format) : Side :=
  { words := upTo f.W f.canon ++ upTo (2 * f.W) f.canon
    sums := [(limbs 64 0 f.W, ⟨1, n - 1⟩), (limbs f.radix f.W f.W, ⟨0, p - 1⟩), (limbs f.radix (2 * f.W) f.W, ⟨0, p - 1⟩)]
    elems := [limbs 64 0 f.W, limbs f.radix f.W f.W, limbs f.radix (2 * f.W) f.W] }

/-- `c` loose elements. -/
def looseOut (c : Nat) (f : Format) : Side :=
  { words := (List.range c).flatMap fun i => upTo (i * f.W) f.loose
    sums := []
    elems := (List.range c).map fun i => limbs f.radix (i * f.W) f.W }

variable (C : Curve) (f : Format)

/-- `g (k ++ x ++ y) = X ++ Y ++ Z`, Jacobian coordinates of `[k] (x, y)`.  The scalar is read off its residue modulo
`p`, as `k < n < p`. -/
def CoreMul (g : List W → List W) : Prop :=
  Meets C.p (mulIn C.p C.n f) (looseOut 3 f) g fun a b =>
    ∀ P : C.Point, IsAff P (a.getD 1 0) (a.getD 2 0) →
      Rep.jac ((a.getD 0 0).val • P) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0)

def CoreBase (g : List W → List W) : Prop :=
  Meets C.p (baseIn C.n f) (looseOut 3 f) g fun a b =>
    Rep.jac ((a.getD 0 0).val • C.G) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0)

def CoreBaseXyzz (g : List W → List W) : Prop :=
  Meets C.p (baseIn C.n f) (looseOut 4 f) g fun a b =>
    Rep.xyzz ((a.getD 0 0).val • C.G) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0) (b.getD 3 0)

end NistP.Cores
