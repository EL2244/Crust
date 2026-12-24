import Quantum.Statement.HashChainRules
import Common.Prog
/-! # Collisions and hash chains, with the adversary's classical calls recorded

HashChainRules counts a classical call of the adversary as queries of width 1, which weakens a cap on depth once h
passes d. Each of these games is won on recorded calls, and a larger record wins more often. So the calls that answer
the adversary's classical calls may be recorded instead, and they then count with the relay's own n calls. In HashChain
they may lie in parts, so they count in m too. With a closed part the relay keeps them off the part, so m stays. Each
rule holds at the least of the two values. -/
noncomputable section
namespace Quantum
open Classical Common
def CollideLooks : Prop := ∀ α, Each α fun o p j q d h => ∀ (k n : ℕ) (γ : ℝ), 0 ≤ γ → let i := max (2 * j * k - 1) 0
  Collide.Resists o p k n γ
    (min (collisionBound (i * q + k * h) (i * d + k * h) n γ) (collisionBound (i * q) (i * d) (n + k * h) γ))
/-- Here h counts the adversary's classical calls with both marks. -/
def HashChainLooks : Prop := ∀ (Q α : Type) (R : Q → Type) (A : Attacker Unit Q R α) o k (q d h : ℕ) (z : HashChain.Sizes) (n m : ℕ) (ε : ℝ),
  A.Meets (fun x => o x && k x) (Marked o k) q d h → 0 ≤ ε → (∀ r < z.R, z.ε r ≤ ε) →
  HashChain.Resists o k (A.shadow ()) z n m (min (chainBound z ε (q + h) (d + h) n m) (chainBound z ε q d (n + h) (m + h)))
def ClosedChainLooks : Prop := ∀ (Q α : Type) (R : Q → Type) (A : Attacker Unit Q R α) o k (q d h ν n m : ℕ) (γ ε : ℝ),
  A.Meets (fun x => o x && k x) (Marked o k) q d h → 0 ≤ ε →
  HashChain.Closed.Resists o k (A.shadow ()) ν n m γ ε
    (min (closedChainBound ν γ ε (q + h) (d + h) n m) (closedChainBound ν γ ε q d (n + h) m))
/-- Two cases where the second value is the smaller one: Collide at q = 2^80, d = 2^32, h = 2^64, k = j = 1 and n = 0, by a
factor above 2^18, and HashChain with one part at q = d = 0, h = 1 and n = m = 0. -/
def LooksMatter : Prop :=
  (∀ γ : ℝ, 0 < γ → 2 ^ 18 * collisionBound (2 ^ 80) (2 ^ 32) (2 ^ 64) γ < collisionBound (2 ^ 80 + 2 ^ 64) (2 ^ 32 + 2 ^ 64) 0 γ) ∧
  chainBound ⟨1, 0, 0, 1 / 16, fun _ => 0⟩ 0 0 0 1 1 < chainBound ⟨1, 0, 0, 1 / 16, fun _ => 0⟩ 0 1 1 0 0
end Quantum
