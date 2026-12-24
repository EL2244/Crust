import NistP.Inversion.MatrixDefs

/-!
# Divsteps as programs on 64-bit words (definitions)

Each definition below is one instruction sequence for a divstep, with the relation that says
which integer state `(y, f, g)` its registers stand for.  The theorems (`PackedSteps.lean`,
`PackedPublic.lean`) say that the sequence performs the step on every state that fits.

In the packed forms the integers `f` and `g` of the state are not the long numbers: they are the low
bits of the long numbers with a mark added high up in `g`, so that one run of steps carries the low
bits and one column of the transition matrix at once (`PackedGroup.lean`).

This file needs no library beyond Lean's core and all programs are computable.
-/
namespace NistP.Inversion

/-- A machine word. -/
abbrev Word := BitVec 64

/-- The word that holds an integer modulo `2^64`. -/
def word (a : Int) : Word := BitVec.ofInt 64 a

/-! ## Instructions that are not plain operators -/

/-- Arithmetic shift right (`sar`, `sarx`). -/
def sar (x : Word) (n : Nat) : Word := x.sshiftRight n

/-- `bzhi` at operand width `w`: the index is the low byte of the second operand; bits from the index
on are cleared, and an index of `w` or more leaves the operand whole.  The sign flag is the result's
top bit. -/
def bzhi {w : Nat} (a : BitVec w) (i : Word) : BitVec w :=
  if i.toNat % 256 < w then a &&& BitVec.ofNat w (2 ^ (i.toNat % 256) - 1) else a

/-- Conditional move: `a` if the flag is set, else `b`. -/
def cmov {α : Type} (c : Bool) (a b : α) : α := if c then a else b

/-- The carry flag of `cmp a, b` (computing `a - b`): `a < b` unsigned. -/
def carryCmp (a b : Word) : Bool := a.ult b

/-- The sign flag of `test` on the low bytes: bit 7 of the conjunction. -/
def signTest8 (a b : Word) : Bool := (a &&& b).getLsbD 7

/-- The overflow flag of `cmp` on the low bytes (computing `a - b`). -/
def overflowCmp8 (a b : Word) : Bool := (a.setWidth 8).ssubOverflow (b.setWidth 8)

/-- Three registers: one for `f`, one for `g`, one for the counter. -/
structure Regs (γ : Type) where
  a : Word
  g : Word
  c : γ
  deriving Repr, DecidableEq

/-- `f` is odd, `|f| ≤ B` and `-B ≤ g < B`.  For even `B` every step keeps this. -/
def State.Fits (B : Int) (s : State) : Prop :=
  s.f % 2 = 1 ∧ -B ≤ s.f ∧ s.f ≤ B ∧ -B ≤ s.g ∧ s.g < B

instance (B : Int) (s : State) : Decidable (s.Fits B) := by unfold State.Fits; infer_instance

/-! ## The masked step on half of the negated `f`

The register `a` holds `(-f - 1)/2`: the odd number `-f` without its lowest bit.  Twelve operations
(copies of registers not counted) without any special instruction. -/

/-- The step with `a = (-f - 1)/2`, `g` itself, and `c = -(y + 1)`. -/
def halvedStep (w : Regs Word) : Regs Word :=
  let b := w.g &&& 1
  let c := sar w.c 63
  let o := -b
  let t := (w.a ^^^ c) &&& o
  let s := c &&& o
  let z := (w.c ^^^ s) - 1
  let y := sar w.g 1 - t
  ⟨w.a - (y &&& s), y, z⟩

/-- The registers of `halvedStep`. -/
def halvedRegs (s : State) : Regs Word := ⟨word ((-s.f - 1) / 2), word s.g, word (-(s.y + 1))⟩

/-- The same with `g` kept complemented, which takes the new `g` off the path to the new `a`. -/
def halvedNotStep (w : Regs Word) : Regs Word :=
  let c := sar w.c 63
  let h := sar w.g 1
  let o := (w.g &&& 1) - 1
  let s := c &&& o
  ⟨w.a + ((h - w.a) &&& s), h + ((w.a ^^^ c) &&& o), (w.c ^^^ s) - 1⟩

/-- The registers of `halvedNotStep`. -/
def halvedNotRegs (s : State) : Regs Word :=
  ⟨word ((-s.f - 1) / 2), word (-s.g - 1), word (-(s.y + 1))⟩

/-! ## Steps that select by `bzhi`

The register `a` holds `64 f` and the register `g` holds `128 g + e` with a stray bit `e`.  The low
byte of the latter is at least 128 for odd `g` and at most 1 for even `g`, so `bzhi a g` is `64 f` or
`0` by the parity of `g`: one instruction makes the mask and applies it. -/

/-- `a = 64 f` and `g = 128 g + e` with `e = 0` or `1`. -/
def ScaledRep {γ : Type} (w : Regs γ) (s : State) : Prop :=
  w.a = word (64 * s.f) ∧ (w.g = word (128 * s.g) ∨ w.g = word (128 * s.g + 1))

/-- Ten instructions; the counter register holds `y`; the exchange is the carry of one comparison. -/
def tenStep (w : Regs Word) : Regs Word :=
  let t := bzhi w.a w.g
  let n := sar w.c 63
  let h := sar w.g 1
  let up := w.c + 1
  let neg := -w.c
  let swap := carryCmp n t
  ⟨cmov swap h w.a, h - (t ^^^ n), cmov swap neg up⟩

/-- The registers of `tenStep`. -/
def TenRep (w : Regs Word) (s : State) : Prop := ScaledRep w s ∧ w.c = word s.y

/-- Ten instructions; the counter register holds `2^63 + y`; the exchange is the sign flag of a
byte-wide `test`. -/
def tenTestStep (w : Regs Word) : Regs Word :=
  let n := sar w.c 63
  let t := bzhi w.a w.g
  let h := sar w.g 1
  let swap := signTest8 n w.g
  ⟨cmov swap h w.a, h + (t ^^^ n) + 1, cmov swap (-w.c) (w.c + 1)⟩

/-- The same words, with the exchange read from the sign flag of `bzhi` on the counter. -/
def tenSignStep (w : Regs Word) : Regs Word :=
  let n := sar w.c 63
  let t := bzhi w.a w.g
  let h := sar w.g 1
  let swap := (bzhi w.c w.g).msb
  ⟨cmov swap h w.a, h + (t ^^^ n) + 1, cmov swap (-w.c) (w.c + 1)⟩

/-- The registers of `tenTestStep` and `tenSignStep`. -/
def BiasedRep (w : Regs Word) (s : State) : Prop := ScaledRep w s ∧ w.c = word (2 ^ 63 + s.y)

/-- Nine instructions.  The counter is updated without a conditional move, by an exclusive or with
`bzhi n g`, which is the mask of an exchange but may be a stray `1`; the counter register holds
`2^63 + 4097 y + 2048` up to an error that grows by at most one a step. -/
def nineStep (w : Regs Word) : Regs Word :=
  let n := sar w.c 63
  let t := bzhi w.a w.g
  let s := bzhi n w.g
  let h := sar w.g 1
  ⟨cmov s.msb h w.a, h + (t ^^^ n) + 1, (w.c ^^^ s) + 4097⟩

/-- The registers of `nineStep`, with an error of at most `E` in the counter. -/
def NineRep (E : Int) (w : Regs Word) (s : State) : Prop :=
  ScaledRep w s ∧ ∃ c : Int, -E ≤ c ∧ c ≤ E ∧ w.c = word (2 ^ 63 + 4097 * s.y + 2048 + c)

/-- The `bzhi` step without conditional moves, for compilers: `a = -64 f`, and the counter register
holds `-64 (y + 1)` with six stray low bits. -/
def maskedBzhiStep (w : Regs Word) : Regs Word :=
  let t := bzhi w.a w.g
  let c := sar w.c 63
  let s := bzhi c w.g
  let p := w.c ^^^ s
  let h := sar w.g 1
  let x := w.a + h
  let u := t ^^^ c
  ⟨w.a - (x &&& s), h - u, p + word (-64)⟩

/-- The registers of `maskedBzhiStep`. -/
def MaskedBzhiRep (w : Regs Word) (s : State) : Prop :=
  w.a = word (-64 * s.f) ∧ (w.g = word (128 * s.g) ∨ w.g = word (128 * s.g + 1)) ∧
  ∃ c : Int, 0 ≤ c ∧ c < 64 ∧ w.c = word (-64 * (s.y + 1) + c)

/-! ## Steps with a public sign

When the sign is public (`publicKind`, the rule of period three) no mask is needed and there is no
stray bit.  The counter needs three operations; several layouts provide them. -/

/-- A layout of the counter: how `y` is stored, negated, incremented, and tested together with the
parity of `g`. -/
structure Counter (γ : Type) where
  enc : Int → γ
  neg : γ → γ
  inc : γ → γ
  /-- the flag of an exchange, from the counter and the register that holds `128 g` -/
  test : γ → Word → Bool

/-- The layout does what it should for all `|y| ≤ Y`. -/
def Counter.Works {γ : Type} (C : Counter γ) (Y : Int) : Prop :=
  ∀ y : Int, -Y ≤ y → y ≤ Y →
    C.neg (C.enc y) = C.enc (-y) ∧ C.inc (C.enc y) = C.enc (y + 1) ∧
    ∀ g : Int, C.test (C.enc y) (word (128 * g)) = decide (g % 2 = 1 ∧ 0 ≤ y)

/-- A step with public sign and increment; `n` is a register that holds the negated counter. -/
def publicStepWith {γ : Type} (C : Counter γ) (add inc : Bool) (n : γ) (w : Regs γ) : Regs γ :=
  let t := bzhi w.a w.g
  let swap := C.test w.c w.g
  let h := sar w.g 1
  ⟨cmov swap h w.a, if add then h + t else h - t, cmov swap n (if inc then C.inc w.c else w.c)⟩

/-- The step with its own negation. -/
def publicStep {γ : Type} (C : Counter γ) (add inc : Bool) (w : Regs γ) : Regs γ :=
  publicStepWith C add inc (C.neg w.c) w

/-- Three steps of the rule of period three with two negations: the first serves two steps. -/
def threeSteps {γ : Type} (C : Counter γ) (w : Regs γ) : Regs γ :=
  let n := C.neg w.c
  let w1 := publicStepWith C false false n w
  let w2 := publicStepWith C false true n w1
  publicStepWith C true true (C.neg w2.c) w2

/-- The registers of the steps with a public sign. -/
def publicRegs {γ : Type} (C : Counter γ) (s : State) : Regs γ :=
  ⟨word (64 * s.f), word (128 * s.g), C.enc s.y⟩

/-- `2^63 + y` in 64 bits. -/
def biased64 : Counter Word where
  enc y := word (2 ^ 63 + y)
  neg c := -c
  inc c := c + 1
  test c g := (bzhi c g).msb

/-- `2^31 + 2 y` in 32 bits. -/
def biased32 : Counter (BitVec 32) where
  enc y := BitVec.ofInt 32 (2 ^ 31 + 2 * y)
  neg c := -c
  inc c := c + 2
  test c g := (bzhi c g).msb

/-- `y` itself, read as a signed byte: the low byte of `128 g` is `-128` or `0`, so subtracting it
overflows exactly when `g` is odd and `y ≥ 0`. -/
def byteCounter : Counter Word where
  enc y := word y
  neg c := -c
  inc c := c + 1
  test c g := overflowCmp8 c g

/-- The counter and its negative in the two halves of a 64-bit word: negation is a rotation (`rorx`,
which writes no flag). -/
def paired64 : Counter Word where
  enc y := word ((2 ^ 31 + y) + 2 ^ 32 * (2 ^ 31 - y))
  neg c := c.rotateRight 32
  inc c := c + word (1 - 2 ^ 32)
  test c g := (bzhi (c.setWidth 32) g).msb

/-- The counter and its negative in the two halves of a 32-bit word. -/
def paired32 : Counter (BitVec 32) where
  enc y := BitVec.ofInt 32 (2 ^ 16 * (2 ^ 15 + y) + (2 ^ 15 - y))
  neg c := c.rotateRight 16
  inc c := c + BitVec.ofInt 32 (2 ^ 16 - 1)
  test c g := (bzhi c g).msb

/-- The same for code that counts `2 y`. -/
def paired32Doubled : Counter (BitVec 32) where
  enc y := BitVec.ofInt 32 (2 ^ 16 * (2 ^ 15 + 2 * y) + (2 ^ 15 - 2 * y))
  neg c := c.rotateRight 16
  inc c := c + BitVec.ofInt 32 (2 ^ 17 - 2)
  test c g := (bzhi c g).msb

/-- Three steps of the rule of period three with the byte counter kept as `y - 1` between blocks, so
that both negations are complements: `-y = ~(y - 1)` and `-y - 1 = ~y`. -/
def threeStepsByte (w : Regs Word) : Regs Word :=
  let w0 : Regs Word := ⟨w.a, w.g, w.c + 1⟩
  let n := ~~~w.c
  let w1 := publicStepWith byteCounter false false n w0
  let w2 := publicStepWith byteCounter false true n w1
  publicStepWith byteCounter true false (~~~w2.c) w2

/-- The registers of `threeStepsByte`. -/
def byteRegs (s : State) : Regs Word := ⟨word (64 * s.f), word (128 * s.g), word (s.y - 1)⟩

-- Small runs against the definition.
example : Nat.repeat halvedStep 6 (halvedRegs (start 11 7)) =
    halvedRegs (run halfDelta (start 11 7) 6) := by decide +kernel
example : Nat.repeat halvedNotStep 6 (halvedNotRegs (start 11 7)) =
    halvedNotRegs (run halfDelta (start 11 7) 6) := by decide +kernel
example : Nat.repeat (threeSteps paired32) 3 (publicRegs paired32 (start 101 37)) =
    publicRegs paired32 (run periodThree (start 101 37) 9) := by decide +kernel
example : Nat.repeat threeStepsByte 3 (byteRegs (start 101 37)) =
    byteRegs (run periodThree (start 101 37) 9) := by decide +kernel

end NistP.Inversion
