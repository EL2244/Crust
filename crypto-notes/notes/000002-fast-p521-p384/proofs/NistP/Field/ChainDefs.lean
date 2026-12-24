/-!
# Addition chains as data

A chain keeps a list of registers, the first of which is the input `x`. A step squares a register
`k` times, multiplies by another register (or not) and appends the result; the last register is
the output. This file imports nothing; soundness and the exponents are in `NistP.Field.Chain`.
-/
namespace NistP.Limbs

universe u

structure ChainStep where
  src : Nat
  squarings : Nat
  mul : Option Nat
  deriving Repr, DecidableEq

abbrev Chain := List ChainStep

/-- Register `i` squared `k` times. -/
def sq (i k : Nat) : ChainStep := ⟨i, k, none⟩
/-- Register `i` squared `k` times, times register `j`. -/
def sm (i k j : Nat) : ChainStep := ⟨i, k, some j⟩

/-- `k` squarings. -/
def sqrN {M : Type u} [Mul M] (x : M) : Nat → M
  | 0 => x
  | k + 1 => sqrN (x * x) k

namespace Chain

def step {M : Type u} [Mul M] (x : M) (regs : List M) (s : ChainStep) : M :=
  let y := sqrN (regs.getD s.src x) s.squarings
  match s.mul with
  | none => y
  | some j => y * regs.getD j x

def run {M : Type u} [Mul M] (x : M) (regs : List M) : Chain → List M
  | [] => regs
  | s :: c => run x (regs ++ [step x regs s]) c

/-- The output of the chain on the input `x`. -/
def eval {M : Type u} [Mul M] (c : Chain) (x : M) : M := (run x [x] c).getLastD x

def stepExp (es : List Nat) (s : ChainStep) : Nat :=
  let y := es.getD s.src 1 * 2 ^ s.squarings
  match s.mul with
  | none => y
  | some j => y + es.getD j 1

def runExp (es : List Nat) : Chain → List Nat
  | [] => es
  | s :: c => runExp (es ++ [stepExp es s]) c

/-- The exponent that the chain computes. -/
def exp (c : Chain) : Nat := (runExp [1] c).getLastD 1

/-- The number of squarings. -/
def squarings (c : Chain) : Nat := (c.map (·.squarings)).sum
/-- The number of multiplications that are not squarings. -/
def products (c : Chain) : Nat := (c.filter (·.mul.isSome)).length

/-- Every step reads registers that exist (`n` of them before the first step). -/
def wellFormed (n : Nat) : Chain → Bool
  | [] => true
  | s :: c => s.src < n && (match s.mul with | none => true | some j => j < n) && wellFormed (n + 1) c

end Chain

/-! ## P-521. Below `x_k` is `x^(2^k - 1)`. -/

/-- `(p - 3)/4 = 2^519 - 1` through `x_k` for k = 1, 2, 4, 8, 16, 32, 64, 65, 129, 130, 259, 260, 519;
every step extends the one before, so no squaring is wasted. -/
def chain521Quarter : Chain :=
  [sm 0 1 0, sm 1 2 1, sm 2 4 2, sm 3 8 3, sm 4 16 4, sm 5 32 5, sm 6 1 0, sm 7 64 6, sm 8 1 0,
   sm 9 129 8, sm 10 1 0, sm 11 259 10]

/-- The same cost through k = 1, 2, 3, 6, 7, 8, 16, .., 512, 519. -/
def chain521QuarterB : Chain :=
  [sm 0 1 0, sm 1 1 0, sm 2 3 2, sm 3 1 0, sm 4 1 0, sm 5 8 5, sm 6 16 6, sm 7 32 7, sm 8 64 8,
   sm 9 128 9, sm 10 256 10, sm 11 7 4]

/-- `p - 2 = 4 (2^519 - 1) + 1`. -/
def chain521Inv : Chain := chain521Quarter ++ [sm 12 2 0]

/-- `p - 2` by doubling up to `x_512`, with `x_7` made apart: four squarings more. -/
def chain521InvPow2 : Chain :=
  [sm 0 1 0, sm 1 1 0, sm 1 2 1, sm 3 3 2, sm 3 4 3, sm 5 8 5, sm 6 16 6, sm 7 32 7, sm 8 64 8,
   sm 9 128 9, sm 10 256 10, sm 11 7 4, sm 12 2 0]

/-- `(p + 1)/4 = 2^519`. -/
def chain521Sqrt : Chain := [sq 0 519]

/-- One squaring, then a routine of 518. -/
def chain521SqrtCode : Chain := [sq 0 1, sq 1 518]

/-! ## P-384: `p` is 255 ones, a zero, 32 ones, 64 zeros, 32 ones. -/

/-- The upper 288 bits of `p`, through `x_k` for k = 1, 2, 3, 6, 12, 15, 30, 60, 120, 240, 255;
register 1 is `x_2`, register 6 is `x_30`. -/
def chain384Top : Chain :=
  [sm 0 1 0, sm 1 1 0, sm 2 3 2, sm 3 6 3, sm 4 3 2, sm 5 15 5, sm 6 30 6, sm 7 60 7, sm 8 120 8,
   sm 9 15 5, sm 10 31 6, sm 11 2 1]

/-- `(p + 1)/4`. -/
def chain384Sqrt : Chain := chain384Top ++ [sm 12 64 0, sq 13 30]
/-- `(p - 3)/4`. -/
def chain384Quarter : Chain := chain384Top ++ [sm 12 94 6]
/-- `p - 2`. -/
def chain384Inv : Chain := chain384Quarter ++ [sm 13 2 0]
/-- `p - 3`, which gives `1/z²` directly. -/
def chain384InvSq : Chain := chain384Quarter ++ [sq 13 2]

/-! ## The group orders: a small table of powers (most of them odd), a run of ones, then sliding
windows. No claim of optimality is made. -/

/-- `n - 2` for P-384. -/
def chain384Ord : Chain :=
  [sq 0 1, sm 1 0 0, sm 2 0 1, sq 3 1, sm 4 0 0, sm 5 0 1, sm 6 0 4, sm 7 0 1, sm 8 0 1,
   sm 8 0 5, sm 10 0 0, sm 10 0 7, sm 12 0 2, sm 13 0 10, sq 14 1, sm 15 0 12, sm 16 8 16,
   sm 17 16 17, sm 18 16 17, sm 19 48 19, sm 20 96 20, sm 21 2 2, sm 22 9 12, sm 23 7 6,
   sm 24 7 9, sm 25 12 13, sm 26 1 0, sm 27 9 9, sm 28 6 11, sm 29 5 7, sm 30 7 13, sm 31 4 5,
   sm 32 10 6, sm 33 10 9, sm 34 6 8, sm 35 8 10, sm 36 5 5, sm 37 7 3, sm 38 8 12, sm 39 4 6,
   sm 40 7 12, sm 41 8 12, sm 42 10 8, sm 43 5 6, sm 44 5 5, sm 45 4 2, sm 46 9 14, sm 47 6 11,
   sm 48 7 7, sm 49 4 0]

/-- `n - 2` for P-521. -/
def chain521Ord : Chain :=
  [sq 0 1, sm 1 0 0, sq 2 1, sm 3 0 0, sm 4 0 1, sm 4 0 3, sm 6 0 3, sm 7 0 3, sq 6 1, sm 9 0 2,
   sm 10 0 0, sm 11 0 1, sm 12 0 4, sm 11 0 6, sm 12 0 10, sm 15 0 5, sm 16 0 14, sm 17 0 16,
   sm 18 0 12, sm 19 0 12, sm 20 0 1, sm 21 0 3, sm 22 8 22, sm 23 16 23, sm 24 32 24,
   sm 25 64 25, sm 26 3 4, sm 27 131 27, sm 28 5 5, sm 29 8 16, sm 30 7 6, sm 31 9 11,
   sm 32 9 10, sm 33 8 21, sm 34 9 21, sm 35 6 8, sm 36 6 14, sm 37 9 22, sm 38 5 7, sm 39 10 0,
   sm 40 5 5, sm 41 11 20, sm 42 9 7, sm 43 5 5, sm 44 6 10, sm 45 9 4, sm 46 4 4, sm 47 9 19,
   sm 48 7 7, sm 49 8 17, sm 50 8 7, sm 51 9 17, sm 52 9 15, sm 53 6 10, sm 54 6 10, sm 55 8 18,
   sm 56 1 0, sm 57 8 18, sm 58 8 11, sm 59 4 5, sm 60 9 13, sm 61 9 8, sm 62 10 4]

end NistP.Limbs
