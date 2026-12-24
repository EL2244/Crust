import NistP.Spec.Exec

/-!
# A checker for primality certificates on elliptic curves

The method of Goldwasser, Kilian, Atkin and Morain. A step `(N, a, x, y)` with next number `q`
claims that `(x, y)` has order `q` on the curve `y^2 = x^3 + a x + b` through it, modulo `N`.
Soundness is in `NistP.Spec.Prime`.
-/
namespace NistP

/-- No number in `2 .. i + 1` divides `n`. -/
def noDivisorUpTo (n : Nat) : Nat → Bool
  | 0 => true
  | i + 1 => !Nat.beq (n % (i + 2)) 0 && noDivisorUpTo n i

/-- Trial division by `2 .. r`, where `n < (r + 1)^2` and `r < n`. -/
def trialPrime (n r : Nat) : Bool :=
  Nat.blt 0 r && Nat.blt r n && Nat.blt n ((r + 1) * (r + 1)) && noDivisorUpTo n (r - 1)

/-- `q (x, y) = 0` and `2 y ≠ 0` modulo every prime factor of `N`. -/
def isOrder (N a x y q : Nat) : Bool :=
  Nat.blt y N && Nat.beq (Nat.gcd (2 * y) N) 1 && isMul N a (q - 1) x y x (N - y)

/-- One step: if `q` is prime then so is `N`. -/
def ecppStep (N a x y q : Nat) : Bool :=
  Nat.blt 1 N && Nat.blt (4 * N) ((q - 1) * (q - 1)) && isOrder N a x y q

/-- A chain of steps `(a, x, y, q)` from `N` down to a number below `(r + 1)^2`. -/
def ecpp (r : Nat) : Nat → List (Nat × Nat × Nat × Nat) → Bool
  | N, [] => trialPrime N r
  | N, (a, x, y, q) :: t => ecppStep N a x y q && ecpp r q t

end NistP
