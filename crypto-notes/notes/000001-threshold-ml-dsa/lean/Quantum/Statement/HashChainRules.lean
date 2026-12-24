import Quantum.Statement.Rules
import Common.OracleGames.Statement.ClosedChain
import Common.Prog
import Common.Oracle
/-! # Collisions and hash chains, for quantum adversaries

The relay's player makes c queries in superposition in δ layers, and n classical calls that the game may record. A
routine of depth i costs 2 i - 1 queries and layers, so a relay that maps one value costs one query. A classical call of
the adversary counts as k queries of width 1 that are not recorded (Looks gives the other count). The sum c + n bounds
the entries of a database. The proofs follow the compressed-oracle method of Zhandry (Crypto 2019) and of Chung, Fehr,
Huang and Liao (Eurocrypt 2021). These values, and the count 2 i - 1, are derived here.
They add classical calls in roots, so they are loose where classical calls lead: at c = 0 the value for collisions is n³ γ,
and the classical bound is n² γ / 2. -/
noncomputable section
namespace Quantum
open Classical Common
/-- The value for marks that meet with chance γ. -/
def collisionBound (c δ n γ : ℝ) : ℝ := (2 * √(2 * δ * c) + n) ^ 2 * ((c + n) * γ)
def CollideRule : Prop := ∀ α, Each α fun o p j q d h => ∀ (k n : ℕ) (γ : ℝ), 0 ≤ γ → let i := max (2 * j * k - 1) 0
  Collide.Resists o p k n γ (collisionBound (i * q + k * h) (i * d + k * h) n γ)
/-- The routine draws nothing and calls oracles alone, and on each path at most one call has the second mark. -/
def Marked {Q β : Type} {R : Q → Type} (o k : Q → Bool) (f : Prog Q R β) : Prop :=
  (∃ j, Law.Plain o f j) ∧ Law.Calls (fun x => o x && k x) f 1
/-- ε bounds each share, and m of the n classical calls lie in parts. -/
def chainBound (z : HashChain.Sizes) (ε c δ n m : ℝ) : ℝ :=
  let ρ := √((c + n) * z.γ)
  let A := 2 * √(δ * c) * (√ε + √((z.R + z.l) * z.ν + 2) * ρ) + n * √(z.ν + 1) * ρ
  (A + √(m * ε + 2 * A * √(m * ε))) ^ 2
/-- Here h counts the adversary's classical calls with both marks. -/
def HashChainRule : Prop := ∀ (Q α : Type) (R : Q → Type) (A : Attacker Unit Q R α) o k (q d h : ℕ) (z : HashChain.Sizes) (n m : ℕ) (ε : ℝ),
  A.Meets (fun x => o x && k x) (Marked o k) q d h → 0 ≤ ε → (∀ r < z.R, z.ε r ≤ ε) →
  HashChain.Resists o k (A.shadow ()) z n m (chainBound z ε (q + h) (d + h) n m)
def closedChainBound (ν γ ε c δ n m : ℝ) : ℝ :=
  (√(m * (ε + (c + n) * γ)) + 2 * √(δ * c * (2 * (c + n) + ν ^ 2 * m) * γ) + n * √((c + n + ν * m) * γ)) ^ 2
def ClosedChainRule : Prop := ∀ (Q α : Type) (R : Q → Type) (A : Attacker Unit Q R α) o k (q d h ν n m : ℕ) (γ ε : ℝ),
  A.Meets (fun x => o x && k x) (Marked o k) q d h → 0 ≤ ε →
  HashChain.Closed.Resists o k (A.shadow ()) ν n m γ ε (closedChainBound ν γ ε (q + h) (d + h) n m)
/-- The value for collisions lies under the one that follows from Theorems 5.7 and 5.26 of Chung, Fehr, Huang and Liao. -/
def CollideUnder : Prop := ∀ c δ n γ : ℝ, 0 ≤ c → 0 ≤ δ → 0 ≤ n → 0 ≤ γ →
  collisionBound c δ n γ ≤ 40 * Real.exp 2 * γ * (c + n) * (√(δ * c) + n) ^ 2
end Quantum
