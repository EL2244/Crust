import NistP.Cores.Common.Spec
/-!
# What a sum over the tables of a key computes

The argument has four points for each of `c` rows; row `r` counts `2 ^ (c - 1 - r)` times, with a minus if bit `r` of `flips` is set.
The result is the sum unless `Z = 0`, and `Z ≠ 0` on the comb entries of one point: the multiples that the bits of a number in `High` pick from four comb tables (`combPick`).
So a function that always returns `Z = 0` does not meet `CoreKey`.
-/
namespace NistP.Cores
open Isa NistP.Arith

/-- How points are stored: the pair `(u, v)` stands for `(s u, s (v - h))`, with `0 ≤ u < p` and `h ≤ v < p + h`. -/
structure KeyForm where
  cols : Nat
  s : Int
  h : Nat
  /-- the teeth of the four tables of that comb -/
  teeth : List Nat

def key384 : KeyForm := ⟨24, 2, (2 ^ 384 - 1 - params384.p) / 2, [4, 4, 4, 5]⟩
def key521 : KeyForm := ⟨36, 1, 0, [4, 4, 4, 3]⟩

def keyIn (p : Nat) (f : Format) (k : KeyForm) : Side :=
  { words := (List.range (8 * k.cols)).flatMap fun i => upTo (i * f.W) f.canon
    sums := (List.range (8 * k.cols)).map fun i =>
      (limbs f.radix (i * f.W) f.W, if i % 2 = 0 then ⟨0, p - 1⟩ else ⟨k.h, p - 1 + k.h⟩)
    elems := (List.range (8 * k.cols)).map fun i => limbs f.radix (i * f.W) f.W }

/-- The weight of point `i`. -/
def keyWeight (cols flips i : Nat) : Int := (if flips.testBit (i / 4) then -1 else 1) * 2 ^ (cols - 1 - i / 4)

def keySum {A : Type} [AddCommGroup A] (cols flips : Nat) (E : Nat → A) : A :=
  ((List.range (4 * cols)).map fun i => keyWeight cols flips i • E i).sum

/-- The multiple of a point that the bits of `h`, as signs, pick for place `i` from four comb tables; tooth `j`, counted through the tables in turn, is `2 ^ (cols * j)`. -/
def combPick (k : KeyForm) (flips h i : Nat) : Int :=
  (if flips.testBit (i / 4) then -1 else 1) * ∑ u ∈ Finset.range (k.teeth.getD (i % 4) 0),
    (if h.testBit (k.cols * ((k.teeth.take (i % 4)).sum + u) + (k.cols - 1 - i / 4)) then 1 else -1) * 2 ^ (k.cols * ((k.teeth.take (i % 4)).sum + u))

/-- The bits of `h` below `B`, as signs, add up to a number between `n` and `2 n`, or between `-2 n` and `-n`. -/
def High (n B h : Nat) : Prop :=
  (n + 2 ^ B ≤ 2 * h ∧ 2 * h + 1 < 2 * n + 2 ^ B) ∨ (2 * h + 1 + n < 2 ^ B ∧ 2 ^ B ≤ 2 * h + 2 * n)

/-- The elements are the points `E` in the stored form. -/
def KeyIn (C : Curve) (k : KeyForm) (a : List C.F) (E : Nat → C.Point) : Prop :=
  ∀ i < 4 * k.cols, IsAff (E i) (k.s * a.getD (2 * i) 0) (k.s * (a.getD (2 * i + 1) 0 - k.h))

/-- The sum, unless `Z = 0`. -/
def KeySums (C : Curve) (k : KeyForm) (flips : Nat) (a b : List C.F) : Prop :=
  ∀ E : Nat → C.Point, KeyIn C k a E → b.getD 2 0 ≠ 0 → Rep.jac (keySum k.cols flips E) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0)

/-- `Z ≠ 0` for the points that such a number picks. -/
def KeyDecides (C : Curve) (k : KeyForm) (flips : Nat) (a b : List C.F) : Prop :=
  ∀ (P : C.Point) (h : Nat), P ≠ 0 → High C.n (k.cols * k.teeth.sum) h → KeyIn C k a (fun i => combPick k flips h i • P) → b.getD 2 0 ≠ 0

/-- The relation between the elements of the argument and of the result. -/
def KeyRel (C : Curve) (k : KeyForm) (flips : Nat) (a b : List C.F) : Prop :=
  KeySums C k flips a b ∧ KeyDecides C k flips a b

def CoreKey (C : Curve) (f : Format) (k : KeyForm) (flips : Nat) (g : List W → List W) : Prop :=
  Meets C.p (keyIn C.p f k) (looseOut 3 f) g (KeyRel C k flips)

/-- The same without `KeyDecides`. -/
def CoreKeySums (C : Curve) (f : Format) (k : KeyForm) (flips : Nat) (g : List W → List W) : Prop :=
  Meets C.p (keyIn C.p f k) (looseOut 3 f) g (KeySums C k flips)

end NistP.Cores
