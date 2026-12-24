/-!
# Euclid's algorithm stopped half way (executable definitions)

The pairs `(u, v)` with `u = v c (mod n)` form a lattice of determinant `n`. This file imports
Lean core only; the theorems are in `Lattice.lean`.
-/
namespace NistP.Vartime

/-- Two vectors `(a, s)` and `(b, t)` of the lattice. -/
structure Basis where
  a : Nat
  s : Int
  b : Nat
  t : Int
  deriving Repr, DecidableEq

/-- One step of the extended Euclidean algorithm. -/
def Basis.step (r : Basis) : Basis := ⟨r.b, r.t, r.a % r.b, r.s - (r.a / r.b : Nat) * r.t⟩

/-- Steps until the remainder is at most `B`. -/
def Basis.reduce (B : Nat) (r : Basis) : Basis := if r.b ≤ B then r else reduce B r.step
termination_by r.b
decreasing_by exact Nat.mod_lt _ (by omega)

/-- The basis for `c` modulo `n` with the first remainder that is at most `B`. -/
def reducedBasis (n c B : Nat) : Basis := Basis.reduce B ⟨n, 0, c, 1⟩

/-- The pair `(u, v)` with `v > 0`. -/
def shortPair (n c B : Nat) : Int × Int :=
  let r := reducedBasis n c B
  if 0 < r.t then (r.b, r.t) else (-r.b, -r.t)

/-- The check of a proposed pair: `v c = u (mod n)`, `v > 0`, both below `2^l` in size. The bound on
`u` serves speed only; soundness needs the congruence and `0 < v < n`. -/
def checkPair (n l : Nat) (c u v : Int) : Bool :=
  (v * c - u) % n == 0 && 0 < v && v < 2 ^ l && u.natAbs < 2 ^ l

example : shortPair 101 37 10 = (10, 3) := by decide +kernel
example : checkPair 101 4 37 10 3 ∧ ¬ checkPair 101 4 37 0 0 ∧ ¬ checkPair 101 4 37 10 4 := by decide

end NistP.Vartime
