import NistP.Inversion.MatrixDefs

/-!
# The Jacobi symbol from divsteps (definitions)

An inversion by divsteps that subtract on an exchange also yields the Jacobi symbol `(g / |f|)` of
its inputs: every step changes the symbol by a sign that depends on two low bits and on the signs of `f`
before and after. All sums below are modulo 2 and are written with `Bool` and exclusive or. This file
needs no library beyond Lean's core and everything in it is computable.
-/
namespace NistP.Inversion

/-- Bit `j` of `x` in two's complement. -/
def bitOf (x : Int) (j : Nat) : Bool := x / 2 ^ j % 2 == 1

/-- The sign bit. -/
def isNeg (x : Int) : Bool := decide (x < 0)

/-- `(-1)^b`. -/
def pm (b : Bool) : Int := if b then -1 else 1

/-- The sum modulo 2 of `t 0, .., t (n-1)`. -/
def xorSum (t : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => xorSum t n ^^ t n

/-- `b (1 + a)`: a bit goes from 0 to 1. -/
def rise (a b : Bool) : Bool := b && !a

/-- The parity of the number of `i < n` at which the bit `a` goes from 0 to 1. -/
def riseSum (a : Nat → Bool) (n : Nat) : Bool := xorSum (fun i => rise (a i) (a (i + 1))) n

/-- For odd `f`: is `f` 3 or 5 modulo 8, that is `(2 / |f|) = -1`? -/
def phi (f : Int) : Bool := bitOf f 1 ^^ bitOf f 2

/-- For odd `f`: is `|f|` 3 modulo 4, that is `(-1 / |f|) = -1`? -/
def psi (f : Int) : Bool := bitOf f 1 ^^ isNeg f

/-- The part of a step's exponent that is read from the low bits of `f` before and after. -/
def lowTerm (f f' : Int) : Bool := phi f' ^^ rise (bitOf f 1) (bitOf f' 1)

/-- The exponent of the sign by which one step changes the symbol. -/
def stepTerm (f f' : Int) : Bool := lowTerm f f' ^^ rise (isNeg f) (isNeg f')

/-- The exponent for `n` steps. -/
def symbolSum (r : Rule) (s : State) (n : Nat) : Bool :=
  xorSum (fun i => stepTerm (run r s i).f (run r s (i + 1)).f) n

/-- The sign of the first component of `T (h, 1)` for an infinitesimal `h > 0`. -/
def Mat.refNeg (T : Mat) : Bool := decide (T.v < 0) || (T.v == 0 && decide (T.u < 0))

/-- The correction between the sign terms of two vectors that go through the same steps:
`a`, `b` are the signs of the first component before and after, `c` is the reference's sign after. -/
def turn (a b c : Bool) : Bool := (b ^^ c) && (b ^^ a)

/-! ## What a group of `N` steps on packed words contributes -/

/-- The packed start of a group: low parts `(X, Z)` of `(f, g)`, and the mark `2^a` beside `Z`. -/
def State.mark (a : Nat) (lo : State) : State := ⟨lo.y, lo.f, lo.g + 2 ^ a⟩

/-- Is the step at this state an exchange? -/
def State.swaps (s : State) : Bool := s.g % 2 != 0 && decide (0 ≤ s.y)

/-- Numbers whose bits 1 and 2 are those of `f` after `i` steps of a group of `N`: the packed run
`w` itself up to `N - 2`; the last two are mended from the next group's start `nx`. -/
def mended (r : Rule) (N : Nat) (w nx : State) (i : Nat) : Int :=
  if i = N then nx.f
  else if i + 1 = N then (if (run r w i).swaps then nx.f - 2 * nx.g else nx.f)
  else (run r w i).f

/-- A group's sum: low terms of the mended words and sign terms of the packed words. -/
def groupSum (r : Rule) (N : Nat) (w nx : State) : Bool :=
  xorSum (fun i => lowTerm (mended r N w nx i) (mended r N w nx (i + 1))) N
    ^^ riseSum (fun i => isNeg (run r w i).f) N

/-- A pass of one group from packed start `w`; `nx` is the next start, `a` and `b` are the signs of
the whole number `f` before and after the pass. -/
def passSum (r : Rule) (N : Nat) (w nx : State) (a b : Bool) : Bool :=
  groupSum r N w nx ^^ turn a b (isNeg (run r w N).f)

/-- A block of two groups of `m` and `n` steps from packed starts `wA` and `wB`; `nx` is the next
block's start, `a` and `b` are the signs of the whole number `f` before and after the block.
Only the entry `v` of the block's matrix is used. -/
def blockSum (r : Rule) (m n : Nat) (wA wB nx : State) (a b : Bool) : Bool :=
  let c := isNeg ((mat (r.drop m) wB n).mul (mat r wA m)).v
  groupSum r m wA wB ^^ groupSum (r.drop m) n wB nx
    ^^ turn (isNeg (run r wA m).f) c (isNeg (run (r.drop m) wB n).f) ^^ turn a b c

/-- The sum over `K` passes of `N` steps each, every pass computed from the low `N` bits of the
numbers at its start and end and from the two signs of `f`. -/
def passesSum (r : Rule) (N a : Nat) (s : State) (K : Nat) : Bool :=
  xorSum (fun k =>
    let W := run r s (k * N)
    let W' := run r s ((k + 1) * N)
    passSum (r.drop (k * N)) N ((W.low N).mark a) (W'.low N) (isNeg W.f) (isNeg W'.f)) K

/-- The block that starts at the state `W` and ends at `W'`, from low bits and the signs of `f`. -/
def blockAt (r : Rule) (m n a : Nat) (W W' : State) : Bool :=
  blockSum r m n ((W.low m).mark a) (((run r W m).low n).mark a) (W'.low m) (isNeg W.f) (isNeg W'.f)

/-- The sum over `K` blocks of `m + n` steps each. -/
def blocksSum (r : Rule) (m n a : Nat) (s : State) (K : Nat) : Bool :=
  xorSum (fun k =>
    blockAt (r.drop (k * (m + n))) m n a (run r s (k * (m + n))) (run r s ((k + 1) * (m + n)))) K

/-- Both numbers negated. -/
def State.neg (s : State) : State := ⟨s.y, -s.f, -s.g⟩

/-- The states at the starts of blocks of `L` steps when every block's result is negated (as by
code that applies minus the block's matrix). -/
def negRun (r : Rule) (L : Nat) (s : State) : Nat → State
  | 0 => s
  | k + 1 => (run (r.drop (k * L)) (negRun r L s k) L).neg

/-- The sum over `K` negating blocks: each block as before, its end being the negative of the next
start `W'`, and for each the sign and bit 1 of the next start's `f`. -/
def negBlocksSum (r : Rule) (m n a : Nat) (s : State) (K : Nat) : Bool :=
  xorSum (fun k =>
    let W := negRun r (m + n) s k
    let W' := negRun r (m + n) s (k + 1)
    let r' := r.drop (k * (m + n))
    blockSum r' m n ((W.low m).mark a) (((run r' W m).low n).mark a) (W'.low m).neg
      (isNeg W.f) (!isNeg W'.f) ^^ psi W'.f) K

/-! ## The group's sum from 64-bit words -/

/-- The exclusive or of the words `t 0, .., t (n-1)`. -/
def xorWords (t : Nat → BitVec 64) : Nat → BitVec 64
  | 0 => 0
  | n + 1 => xorWords t n ^^^ t n

/-- Two accumulators, `a ^= C (i+1)` and `b ^= C (i+1) & ~C i`, and four of their bits. -/
def wordsSum (t : Nat) (C : Nat → BitVec 64) (N : Nat) : Bool :=
  let a := xorWords (fun i => C (i + 1)) N
  let b := xorWords (fun i => C (i + 1) &&& ~~~C i) N
  a.getLsbD t ^^ a.getLsbD (t + 1) ^^ b.getLsbD t ^^ b.getLsbD 63

/-- The word that holds `f`: `2^t f / 2` rounded down, so `(f - 1)/2` for `t = 0` and `64 f` for
`t = 7`.  Bits 1 and 2 of `f` are its bits `t` and `t + 1`. -/
def encF (t : Nat) (f : Int) : BitVec 64 := BitVec.ofInt 64 (2 ^ t * f / 2)

/-- `hi` with its low 32 bits replaced by those of `lo`. -/
def mendLow (hi lo : BitVec 64) : BitVec 64 :=
  (hi &&& 0xffffffff00000000#64) ||| (lo &&& 0x00000000ffffffff#64)

/-- The words of a group after the last two have been mended. -/
def groupWords (t : Nat) (r : Rule) (N : Nat) (w nx : State) (i : Nat) : BitVec 64 :=
  if N ≤ i + 1 then mendLow (encF t (run r w i).f) (encF t (mended r N w nx i))
  else encF t (run r w i).f

/-! ## Positive divsteps (variable time) -/

/-- The state of the variable-time algorithm on nonnegative numbers, with the sign so far. -/
structure PosState where
  f : Nat
  g : Nat
  jac : Bool
  deriving Repr, DecidableEq

/-- Its operations: divide `g` by `2^z`; exchange `f` and `g`; add `w f` to `g`. -/
inductive PosOp where
  | shift (z : Nat)
  | swap
  | add (w : Nat)
  deriving Repr, DecidableEq

/-- An operation is allowed if the division is exact, or the new `f` is odd. -/
def PosOp.ok : PosOp → PosState → Bool
  | .shift z, s => s.g % 2 ^ z == 0
  | .swap, s => s.g % 2 == 1
  | .add _, _ => true

/-- The effect of an operation; the sign is updated from low bits only. -/
def PosOp.apply : PosOp → PosState → PosState
  | .shift z, s => ⟨s.f, s.g / 2 ^ z, s.jac ^^ (z.testBit 0 && (s.f.testBit 1 ^^ s.f.testBit 2))⟩
  | .swap, s => ⟨s.g, s.f, s.jac ^^ (s.f.testBit 1 && s.g.testBit 1)⟩
  | .add w, s => ⟨s.f, s.g + w * s.f, s.jac⟩

/-- A sequence of operations; `none` if one of them is not allowed. -/
def posRun : List PosOp → PosState → Option PosState
  | [], s => some s
  | o :: l, s => if o.ok s then posRun l (o.apply s) else none

/-- The total number of bits shifted out. -/
def posShifts : List PosOp → Nat
  | [] => 0
  | .shift z :: l => z + posShifts l
  | _ :: l => posShifts l

end NistP.Inversion
