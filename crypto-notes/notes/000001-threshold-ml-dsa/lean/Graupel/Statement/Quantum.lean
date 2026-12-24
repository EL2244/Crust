import Graupel.Statement.Claim
/-! # Graupel: unforgeability against a quantum adversary

The adversary calls the random oracles in superposition, and sends classical messages to the honest parties. Its shadow
is the classical program that plays it by Born's rule, so the game and the reductions of the classical claim apply to
the shadow. The model, the premise on the evaluator, the caps and the count at the first online round are those of the
classical claim. Solvers says what the reductions ask as quantum programs. -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- A quantum program in the game's interface. -/
abbrev QuantumAdversary := Quantum.Attacker (Given E) (Move (scheme F T N)) Move.Reply (Forgery types)
/-- The bound, where D is the product of depth and calls in superposition, plus the count of the classical bound. Each
root is squared again, and (√a + √b) ^ 2 = a + b + 2 √(a b) is at most 2 a + 2 b. So each of the two squares costs an
advantage a factor 2 at most, and not half its bits. At D = 0 this is the classical bound for no calls plus
2 ^ (-193). The term on calls beside the lattice terms is D / 2 ^ 252, where the classical bound has n / 2 ^ 255. -/
def quantumBound (D ε outer machinery core : ℝ) : ℝ :=
  let Z := (√(machinery + rejection core) + √(D / 2 ^ 252)) ^ 2
  outer + (√(ε + 2 ^ (-193 : ℝ) + (1.048 * Z) ^ (4095 / 4096 : ℝ)) + √(D / 2 ^ 316) + D / 2 ^ 250) ^ 2
/-- Unforgeability in the quantum random oracle model. The adversary makes q calls in superposition in d layers, h
classical oracle calls, and sends M messages. -/
def QuantumUnforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : QuantumAdversary F T N) (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) → let A : Adversary F T N := B.shadow
  forge F T N .opened C A ≤ quantumBound (d * q + calls (q + h) M) ε (advPrf F T N C A .opened + advCollision F T N C A)
    (advOpening F T N C A + advCircular F T N C A + advGenerator F T N C A + advLock F T N C A)
    (advForgery F T N C A)
end Graupel
