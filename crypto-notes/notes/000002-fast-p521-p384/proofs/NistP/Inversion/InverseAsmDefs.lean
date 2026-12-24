import NistP.Inversion.PackedMoreDefs
import NistP.Inversion.InverseWordDefs

/-!
# A packed group of the ten-instruction step (definitions)

A model of packed groups of 26 steps (no code runs it).  A group starts from the low 26 bits `f0, g0` of
`f, g`, takes `N ≤ 26` steps on `64 f0` and `128 g0 + 2^62`, and ends with `64 f1 + 2^33 V` and
`128 g1 + e + 2^34 R`, where `(V, R) = 2^(28-N) (v, r)`: the matrix of a group comes out scaled to
`2^28`, that of two groups to `2^56`.  Here `(u v; q r)` is the matrix of the `N` steps, `f1, g1` are
what the steps make of `f0, g0` (`2^N f1 = u f0 + v g0`, `2^N g1 = q f0 + r g0`), and `e` is a stray
bit.  This file needs no library beyond Lean's core.
-/
namespace NistP.Inversion

/-- The low half of a word, as a 32-bit instruction leaves it. -/
def lo32 (x : Word) : Word := x &&& 0xffffffff

/-- One Newton step for `-1/x` in 32-bit registers. -/
def asmNewton (x i : Word) : Word := lo32 (i * lo32 (lo32 (i * x) + 2))

/-- From `a0 = 64 f0` and `h0 = 64 g0`: the pair `(nb, na) = (g0 i, 2^22 i)` for `i = -1/f0`, modulo
`2^32`. -/
def asmInverse (a0 h0 : Word) : Word × Word :=
  let x := lo32 a0 >>> 6
  let i := lo32 (lo32 (lo32 (3 * x) ^^^ 0xfffffffd) + 1)
  let i := asmNewton x (asmNewton x (asmNewton x i))
  (lo32 ((lo32 h0 >>> 6) * i), lo32 (i <<< 22))

/-- The registers between groups: `a = 64 f0`, an index word `g`, `h = 64 g0`, the counter. -/
structure Chain where
  a : Word
  g : Word
  h : Word
  y : Word
  deriving Repr, DecidableEq

/-- The registers stand for the low 26 bits of the state. -/
def Chain.Starts (c : Chain) (s : State) : Prop :=
  c.a = word (64 * (s.f % 2 ^ 26)) ∧ c.h = word (64 * (s.g % 2 ^ 26)) ∧
  ((c.g.toNat : Int) % 256 = 128 * s.g % 256 ∨ (c.g.toNat : Int) % 256 = 128 * s.g % 256 + 1) ∧
  c.y = word s.y

/-- `N ≥ 1` steps; the first adds the mark to `h` instead of shifting. -/
def asmSteps (N : Nat) (c : Chain) : Regs Word :=
  Nat.repeat tenStep (N - 1) (tenStepSplit c.a c.g (c.h + word (2 ^ 61)) c.y)

/-- What the hand-over leaves: the next registers and four kept words, `sa = 64 f1 + 2^33 V`,
`sh = 64 g1 + 2^33 R` (half of the word of `g`), `sv = V` and `sr = R`. -/
structure Joint where
  next : Chain
  sa : Word
  sh : Word
  sv : Word
  sr : Word
  deriving Repr, DecidableEq

/-- The hand-over of two inner batches; `w = 16 (g / 2^26 + nb (f / 2^26))` modulo `2^32`, `nb = -g0/f0`. -/
def asmJoint (p : Regs Word) (w : Word) : Joint :=
  let r := sar (p.g + word (2 ^ 33)) 34
  let v := sar (p.a + word (2 ^ 32)) 33
  let h := sar p.g 1
  ⟨⟨lo32 (p.a + w * v), p.g + 2 * (w * r), lo32 (h + w * r), p.c⟩, p.a, h, v, r⟩

/-- An entry of the first column from the kept word, the entry of the second column and the inverse. -/
def asmColumn (sa sv na nb : Word) : Word := sx32 (lo32 (sv * nb) - lo32 (sa * na))

/-- The bits from 26 on of the new number, from a row of the matrix and the old high parts. -/
def asmHigh (u sa v fh gh : Word) : Word := (u * fh + sa + v * gh) >>> 32

/-- A whole inner batch: steps, hand-over, and the first column `(U, Q)`. -/
def asmGroup (N : Nat) (c : Chain) (w : Word) : Joint × Word × Word :=
  let i := asmInverse c.a c.h
  let j := asmJoint (asmSteps N c) w
  (j, asmColumn j.sa j.sv i.2 i.1, asmColumn j.sh j.sr i.2 i.1)

/-- The result of two groups: the next registers and the four entries of the product matrix. -/
structure AsmPass where
  next : Chain
  u : Word
  v : Word
  q : Word
  r : Word
  deriving Repr, DecidableEq

/-- A pass of two groups; `fh = 16 (f / 2^26)` and `gh = 16 (g / 2^26) - 2^33`. -/
def asmPass (N : Nat) (c : Chain) (fh gh : Word) : AsmPass :=
  let w0 := fh * (asmInverse c.a c.h).1 + gh
  let A := asmGroup N c w0
  let fb := asmHigh A.2.1 A.1.sa A.1.sv fh gh
  let gb := asmHigh A.2.2 A.1.sh A.1.sr fh gh
  let w1 := (fb * (asmInverse A.1.next.a A.1.next.h).1 + gb) <<< 4
  let B := asmGroup N A.1.next w1
  ⟨B.1.next, B.2.1 * A.2.1 + B.1.sv * A.2.2, B.2.1 * A.1.sv + B.1.sv * A.1.sr,
    B.2.2 * A.2.1 + B.1.sr * A.2.2, B.2.2 * A.1.sv + B.1.sr * A.1.sr⟩

/-- A matrix times a number. -/
def Mat.scale (k : Int) (T : Mat) : Mat := ⟨k * T.u, k * T.v, k * T.q, k * T.r⟩

end NistP.Inversion
