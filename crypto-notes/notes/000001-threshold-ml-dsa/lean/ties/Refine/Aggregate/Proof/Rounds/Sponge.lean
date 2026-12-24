import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Logic.Function.Iterate
namespace Refine.Aggregate.Math.Keccak

abbrev Lane := BitVec 64
abbrev State := Vector Lane 25
def lane (A : State) (l : ℕ) : Lane := A[l]?.getD 0
def cell (A : State) (x y : ℕ) : Lane := lane A (x % 5 + 5 * (y % 5))
def cells (f : ℕ → ℕ → Lane) : State := Vector.ofFn fun l => f (l % 5) (l / 5)

def parity (A : State) (x : ℕ) : Lane := cell A x 0 ^^^ cell A x 1 ^^^ cell A x 2 ^^^ cell A x 3 ^^^ cell A x 4
def theta (A : State) : State := cells fun x y => cell A x y ^^^ (parity A (x + 4) ^^^ (parity A (x + 1)).rotateLeft 1)
def offset (x y : ℕ) : ℕ := ((List.range 24).map fun t =>
  if (fun p : ℕ × ℕ => (p.2, (2 * p.1 + 3 * p.2) % 5))^[t] (1, 0) = (x, y) then (t + 1) * (t + 2) / 2 % 64 else 0).sum
def rho (A : State) : State := cells fun x y => (cell A x y).rotateLeft (offset x y)
def pi (A : State) : State := cells fun x y => cell A (x + 3 * y) x
def chi (A : State) : State := cells fun x y => cell A x y ^^^ (~~~cell A (x + 1) y &&& cell A (x + 2) y)
def rc (t : ℕ) : ℕ := (fun R : ℕ => if 2 * R < 256 then 2 * R else (2 * R) ^^^ 0x171)^[t % 255] 1 % 2
def constant (ir : ℕ) : Lane := .ofNat 64 ((List.range 7).map fun j => rc (j + 7 * ir) * 2 ^ (2 ^ j - 1)).sum
def iota (c : Lane) (A : State) : State := A.set 0 (A[0] ^^^ c)
def round (A : State) (c : Lane) : State := iota c (chi (pi (rho (theta A))))
@[irreducible] def keccakP (n : ℕ) (A : State) : State := ((List.range' (24 - n) n).map constant).foldl round A

end Refine.Aggregate.Math.Keccak
