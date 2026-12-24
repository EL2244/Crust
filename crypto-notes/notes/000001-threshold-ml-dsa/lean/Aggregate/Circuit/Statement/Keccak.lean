import Common.Seal
import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Circuit.Statement.Nibbles
import Aggregate.Outer.Statement.Rounds
import Standards.Fips202
/-! # Keccak-f[1600] step by step

The steps theta, rho, pi and chi are those of FIPS 202 in note 000014, on a state read as a bit function. A round takes
its constant as a word, which the circuit holds as data. Section 2 of specs/aggregate-inner-proof.md uses these
rounds to state each call of the permutation in the slot circuit. -/

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Zerocheck

/-- A Keccak state is a function from positions to bits. For a state A, the value A x y z is bit z of the lane at column x
and row y, with x, y < 5 and z < 64. That lane has the number x + 5 y in the usual numbering. -/
abbrev St := Fin 5 → Fin 5 → Fin 64 → Bool

open Standards.Fips202 (StateArray array θ ρ π χ)

/-- A map on the state arrays of FIPS 202 as a map on states. -/
def onArray (f : StateArray 1600 → StateArray 1600) (A : St) : St := fun x y z => (f (array A))[x][y][z]

/-- The steps theta, rho, pi and chi, Algorithms 1 to 4 of FIPS 202. -/
@[irreducible] def theta : St → St := Seal.wrap <| onArray θ
@[irreducible] def rho : St → St := Seal.wrap <| onArray ρ
@[irreducible] def piStep : St → St := Seal.wrap <| onArray π
@[irreducible] def chiStep : St → St := Seal.wrap <| onArray χ

/-- The bit that iota adds at position `x`, `y`, `z`. It is bit `z` of the round constant `rc` for the lane at column 0
and row 0, and false for every other lane. -/
def rcBit (rc : W) (x y : Fin 5) (z : Fin 64) : Bool := decide (x = 0 ∧ y = 0) && rc.getLsbD z

/-- The step iota of FIPS 202 with the round constant `rc` given as a word. It XORs `rc` into the lane at column 0 and row
0 and leaves the other lanes unchanged. -/
def iota (rc : W) (A : St) : St := fun x y z => A x y z ^^ rcBit rc x y z

/-- The linear part of a round: theta, then rho, then pi. -/
def lin (A : St) : St := piStep (rho (theta A))

/-- One round of Keccak-f with the round constant `rc`. It applies `lin`, then chi, then iota with `rc`. -/
def rnd (A : St) (rc : W) : St := iota rc (chiStep (lin A))

/-- The 24 round constants of Keccak-f[1600] as words, round 0 first. -/
def RC : List W :=
  [0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
   0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
   0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
   0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
   0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
   0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

end Aggregate.Circuit.Rounds.Zerocheck
