import Isa.Word
/-!
# Doubles that stand for integers

A finite double whose value is `X * 2^(k - 1074)` stands for the integer `X` on the grid `k`
(`F64.val` counts in units of 2^-1074).
-/
namespace NistP.Arith
open Isa

/-- The integer that `w` stands for on the grid `k`, as a word; 2^63 if there is none below 2^62 in size. -/
def f2i (k : Nat) (w : W) : W :=
  if F64.expo w ≠ 2047 ∧ F64.val w % 2 ^ k = 0 ∧ (F64.val w / 2 ^ k).natAbs < 2 ^ 62 then
    BitVec.ofInt 64 (F64.val w / 2 ^ k) else 0x8000000000000000

/-- `x / 2^j` rounded to the nearest integer, ties to even. -/
def rneI (x : Int) (j : Nat) : Int := if x < 0 then -(F64.rne x.natAbs j : Int) else F64.rne x.natAbs j

def vbase : Nat := 16777216

/-- The number under which the view of word `n` on the grid `k` is known. -/
def vnode (k n : Nat) : Nat := (k + 1) * vbase + n

/-- Words with their views as doubles. -/
def vext (σ : Nat → W) (i : Nat) : W := if i < vbase then σ i else f2i (i / vbase - 1) (σ (i % vbase))

end NistP.Arith
