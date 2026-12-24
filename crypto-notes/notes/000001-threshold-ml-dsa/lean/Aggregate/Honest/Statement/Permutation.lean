import Aggregate.Circuit.Statement.Fidelity.Recorder
/-! # The permutation on machine words

The last twelve rounds of Keccak-f, on 25 lanes. This file imports no library, so that tests can be compiled. -/
open Aggregate.Iop.Fidelity

namespace Aggregate.Honest.Permutation

/-- A Keccak state as a function from the coordinates `x` and `y`, each below 5, to a lane of 64 bits. -/
abbrev Lanes := Fin 5 → Fin 5 → BitVec 64

/-- Reads the array `v` as a state. The lane at `x`, `y` is entry x + 5 y of `v`, or zero if `v` has no such entry. -/
def get (v : Array (BitVec 64)) : Lanes := fun x y => v.getD (x.val + 5 * y.val) 0

/-- Stores the state `f` as an array of 25 lanes, so that each lane is computed once. Entry l is the lane at x = l mod 5
and y = l div 5. -/
def keep (f : Lanes) : Array (BitVec 64) :=
  Array.ofFn (n := 25) fun l => f (Fin.ofNat 5 l.val) (Fin.ofNat 5 (l.val / 5))

/-- The XOR of the five lanes of `a` whose first coordinate is `x`. -/
def col (a : Lanes) (x : Fin 5) : BitVec 64 := a x 0 ^^^ (a x 1 ^^^ (a x 2 ^^^ (a x 3 ^^^ a x 4)))
/-- The step theta of Keccak. It XORs into the lane at `x`, `y` the parity `col a (x - 1)` and the parity `col a (x + 1)`
rotated left by one bit. The index `x` is read modulo 5. -/
def theta (a : Lanes) : Lanes := fun x y => a x y ^^^ col a (x - 1) ^^^ (col a (x + 1)).rotateLeft 1

/-- The rotation offsets of the step rho of Keccak. Entry x + 5 y is the offset of the lane at x, y. -/
def offs : List Nat := [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
/-- The step rho of Keccak. It rotates the lane at `x`, `y` left by entry x + 5 y of `offs`. -/
def rho (a : Lanes) : Lanes := fun x y => (a x y).rotateLeft (offs.getD (x.val + 5 * y.val) 0)
/-- The step pi of Keccak. The output lane at `x`, `y` is the input lane at x + 3 y, x, with indices modulo 5. -/
def pi (a : Lanes) : Lanes := fun x y => a (x + 3 * y) x
/-- The step chi of Keccak. It XORs into the lane at `x`, `y` the AND of the complement of the lane at x + 1, y with the
lane at x + 2, y. The index `x` is read modulo 5. -/
def chi (a : Lanes) : Lanes := fun x y => a x y ^^^ (~~~(a (x + 1) y) &&& a (x + 2) y)
/-- The step iota of Keccak. It XORs the round constant `rc`, taken modulo 2^64, into the lane at 0, 0 and keeps the other
lanes. -/
def iota (rc : Nat) (a : Lanes) : Lanes := fun x y =>
  a x y ^^^ if x = 0 ∧ y = 0 then BitVec.ofNat 64 rc else 0

/-- The constants of rounds 12 to 23 of Keccak-f, in order. Entry 6 j + i is RC(j, i) of section 7.1 of specs/aggregate-proof-system.md. -/
def consts : List Nat :=
  [0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
   0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
   0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- One round of Keccak-f with the constant `rc`, on a state stored as an array. It applies `theta`, `rho`, `pi`, `chi`
and `iota` in this order and returns an array of 25 lanes. -/
def round (rc : Nat) (v : Array (BitVec 64)) : Array (BitVec 64) :=
  let a := keep (theta (get v))
  let b := keep (pi (rho (get a)))
  keep (iota rc (chi (get b)))

/-- `run j v i` applies `i` rounds to the state `v`, starting at the first round of half `j` of `p12`. The rounds take
entries 6 j to 6 j + i - 1 of `consts` in order, and zero past the end of that list. -/
def run (j : Nat) (v : Array (BitVec 64)) : Nat → Array (BitVec 64)
  | 0 => v
  | i + 1 => round (consts.getD (6 * j + i) 0) (run j v i)

variable (t : Nat → UInt64)

def input (id : Nat) : Lanes := fun x y =>
  let l := x.val + 5 * y.val
  if l < 16 then (t (unitCol id l)).toBitVec else if 17 ≤ l then (t (unitCol id (l - 1))).toBitVec else 0

def unit (id : Nat) : Bool :=
  let o := run 1 (run 0 (keep (input t id)) 6) 6
  (List.range 15).all fun i => (t (unitCol id (49 + i))).toBitVec == o.getD (if i < 7 then i else i + 10) 0

end Aggregate.Honest.Permutation
