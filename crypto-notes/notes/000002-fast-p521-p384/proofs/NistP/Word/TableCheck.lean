import NistP.Spec.CombCheck
import NistP.Arith.Spec
/-!
# Checking stored multiples of the base point

A table stores a point `(x, y)` as a pair of integers `(X, Y)` with `x = ax X + bx` and `y = ay Y + by`
modulo `p`.  The proofs are in `TableCheckSound.lean`.
-/
namespace NistP.Word
open Isa NistP.Arith

structure Scale where
  ax : Int := 1
  bx : Int := 0
  ay : Int := 1
  by' : Int := 0
  deriving DecidableEq, Repr, Inhabited

/-- The reduced coordinates that a stored pair stands for. -/
def Scale.point (s : Scale) (p : Nat) (e : Int × Int) : Nat × Nat :=
  (((s.ax * e.1 + s.bx) % p).toNat, ((s.ay * e.2 + s.by') % p).toNat)

/-- `h` is a point of the curve and `d h` is the base point. -/
def isRoot (c : Params) (d : Nat) (h : Nat × Nat) : Bool :=
  c.onCurve h.1 h.2 && c.isMul d h (c.gx, c.gy)

/-- The stored pairs are the entries of the tables `ts`, as multiples of `h`. -/
def areCombs (c : Params) (s : Scale) (h : Nat × Nat) : List Sched.Table → List (List (Int × Int)) → Bool
  | [], [] => true
  | t :: ts, l :: ls => c.isComb t h (l.map (s.point c.p)) && areCombs c s h ts ls
  | _, _ => false

/-- Successive elements, two by two. -/
def pairs : List Int → List (Int × Int)
  | a :: b :: r => (a, b) :: pairs r
  | _ => []

/-- `n` rows of `w` words. -/
def rows (w : Nat) : Nat → List W → List (List W)
  | 0, _ => []
  | n + 1, l => l.take w :: rows w n (l.drop w)

/-- The first two elements of a side, read from a row of words. -/
def rowPair (o : Side) (y : List W) : Int × Int := ((o.vals y).getD 0 0, (o.vals y).getD 1 0)

end NistP.Word
