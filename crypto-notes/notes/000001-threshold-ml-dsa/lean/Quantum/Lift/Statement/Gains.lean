import Common.Hops.Gains
import Quantum.Statement.Looks
import Quantum.Hybrid.Statement
/-! # How a design says that its bound holds for quantum adversaries

A design proves `FromGains o P`: its bound `P A v` holds for each program `A` whose gains on oracles are at most `v`. Then the
bound holds for classical adversaries and for shadows, each at its own gains.

This says something on quantum adversaries only under three duties, which a design must meet and which these definitions
do not check. The game answers oracle calls from tables (`Tabled`, or a pointwise host, so that `Born` applies). `P` limits
messages alone, since a shadow calls every point and a premise on its calls is unmet (the control `CountsVoid`). Each
reduction in `P` lifts (`Lift`, `Lifts`).

The value for hiding is that of Ambainis, Hamburg and Unruh (Theorem 3) for a set that is hidden statistically. The other
values rest on the proofs in this library, and `Quantum.Statement.Rules` sets them beside the published ones. The value for
small range is cubic in classical calls, and that for reprogramming has a root, so at `q = 0` they are weaker than
`Gains.counted`. In `sharp` the value for collisions meets the birthday count there. -/
noncomputable section
namespace Quantum
open Common
variable {I Q α : Type} {R : Q → Type} (o : Q → Bool) (P : (I → Prog Q R α) → Gains → Prop)
def FromGains : Prop := ∀ A (v : Gains), v.Bounds o A → P A v
def ForClassical : Prop := ∀ A q, (∀ i, Law.Calls o (A i) q) → P A (.counted q)
/-- The gains of a quantum adversary, with the least of three values for collisions. -/
def sharp (q d h : ℕ) : Gains :=
  { Gains.quantum q d h with
    collide := fun k n γ => let i : ℝ := max (2 * k - 1) 0
      min (min (collisionBound (i * q + k * h) (i * d + k * h) n γ) (collisionBound (i * q) (i * d) (n + k * h) γ))
        (Hybrid.factor (i * q) (i * d) (n + k * h) * γ) }
def ForQuantum : Prop := ∀ (A : Attacker I Q R α) q d h, A.Caps o 1 q d h →
  P A.shadow (.quantum q d h) ∧ P A.shadow (sharp q d h)
def BothWays : Prop := ∀ (I Q α : Type) (R : Q → Type) o (P : (I → Prog Q R α) → Gains → Prop),
  FromGains o P → ForClassical o P ∧ ForQuantum o P
end Quantum
