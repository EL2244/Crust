import NistP.Inversion.PackedDefs
import NistP.Inversion.InverseDefs

/-!
# A packed group with `f` negated, on 64-bit words (definitions)

Start and end of a group of `N ≤ 30` steps of `halvedStep`.  The numbers are `-f` and `g`; the
words start as `X = f0` (held as `(X - 1)/2`) and `Y = g0 + 2^(N+1) 2^N`, where `f0, g0` are the low
`N` bits of `-f` and `g`.  This file needs no library beyond Lean's core.
-/
namespace NistP.Inversion

/-- `1/f` modulo `2^40` for odd `f`: five bits, then three Newton steps. -/
def inv40 (f : Word) : Word :=
  let i := (3 * f) ^^^ 2
  let i := i * (2 - f * i)
  let i := i * (2 - f * i)
  i * (2 - f * i)

/-- The registers at the start of a group. -/
def halvedInit (N : Nat) (f0 g0 z : Word) : Regs Word := ⟨f0 >>> 1, g0 + word (2 ^ (2 * N + 1)), z⟩

/-- What the end of a group delivers: the matrix, the low bits for the next group, and the new
numbers modulo a power of two. -/
structure GroupEnd where
  u : Word
  v : Word
  q : Word
  r : Word
  f0 : Word
  g0 : Word
  f : Word
  g : Word
  deriving Repr, DecidableEq

/-- Sign extension of the low 32 bits. -/
def sx32 (w : Word) : Word := sar (w <<< 32) 32

/-- The end of a group: `x, y` are the registers after the steps, `inv = 1/f0`, `ratio = g0/f0`, and
`fh, gh` are the bits of the numbers above the low `N`. -/
def halvedFinish (N : Nat) (x y inv ratio fh gh : Word) : GroupEnd :=
  let low := word (2 ^ N - 1)
  let c := gh - ratio * fh
  let v := sar (x + word (2 ^ (N - 1))) N
  let r := sar (y + word (2 ^ N)) (N + 1)
  let f1 := 2 * x + 1 - (v <<< (N + 1))
  let g1 := y - (r <<< (N + 1))
  let high := inv <<< N
  let u := sx32 (f1 * high - v * ratio)
  let q := sx32 (g1 * high - r * ratio)
  ⟨u, v, q, r, (f1 + v * c) &&& low, (g1 + r * c) &&& low, f1 + u * fh + v * gh, g1 + q * fh + r * gh⟩

/-- A whole group: the new counter word and the group's end. -/
def halvedGroup (N : Nat) (f0 g0 z fh gh : Word) : Word × GroupEnd :=
  let w := Nat.repeat halvedStep N (halvedInit N f0 g0 z)
  (w.c, halvedFinish N w.a w.g (inv40 f0) (g0 * inv40 f0) fh gh)

/-- The matrix that acts on `(-f, g)` as `T` acts on `(f, g)`. -/
def Mat.conj (T : Mat) : Mat := ⟨T.u, -T.v, -T.q, T.r⟩

/-- The matrix in the words of a group's end, read as signed numbers. -/
def GroupEnd.mat (o : GroupEnd) : Mat := ⟨o.u.toInt, o.v.toInt, o.q.toInt, o.r.toInt⟩

/-! ## The whole portable inversion, with the long numbers as integers -/

/-- Long numbers (`f` and `d` negated, one pass behind), the waiting matrix, and the three words. -/
structure Portable where
  f : Int
  g : Int
  d : Int
  e : Int
  P : Mat
  z : Word
  f0 : Word
  g0 : Word

/-- A pass of two groups of `N` steps; `w = -1/M` modulo `2^(2N)`. -/
def Portable.pass (M w : Int) (N : Nat) (s : Portable) : Portable :=
  let f := (s.P.u * s.f + s.P.v * s.g) / 2 ^ (2 * N)
  let g := (s.P.q * s.f + s.P.r * s.g) / 2 ^ (2 * N)
  let A := halvedGroup N s.f0 s.g0 s.z (word (f / 2 ^ N)) (word (g / 2 ^ N))
  let B := halvedGroup N A.2.f0 A.2.g0 A.1 (A.2.f >>> N) (A.2.g >>> N)
  ⟨f, g, montDiv M w (2 * N) (s.P.u * s.d + s.P.v * s.e),
    montDiv M w (2 * N) (s.P.q * s.d + s.P.r * s.e), B.2.mat.mul A.2.mat, B.1, B.2.f0, B.2.g0⟩

/-- The start. -/
def Portable.start (M x : Int) (N : Nat) : Portable :=
  ⟨-M, x, 0, 1, ⟨2 ^ (2 * N), 0, 0, 2 ^ (2 * N)⟩, word (-1), word (-M % 2 ^ N), word (x % 2 ^ N)⟩

/-- The inverse of `x` modulo `M = 2^n - δ`. -/
def portableInverse (n : Nat) (δ w : Int) (N passes : Nat) (x : Int) : Int :=
  let M := 2 ^ n - δ
  let s := Nat.repeat (Portable.pass M w N) passes (Portable.start M x N)
  let σ : Int := if s.f0.getLsbD 1 then -1 else 1
  foldFinish n δ 32 (montDiv M w (2 * N) (σ * s.P.u * s.d + σ * s.P.v * s.e))

end NistP.Inversion
