import Quantum.Statement.Model
import Common.OracleGames.Statement.HideStems
import Common.OracleGames.Statement.ReprogramMany
import Common.Prog
/-! # The rules on oracles, for quantum adversaries

A is an adversary with q slots (queries in superposition) in d layers, routines of at most j calls for a slot, and h
classical calls of oracles. A relay answers a call by at most k calls and makes at most n calls of its own. So its
player has routines of j k calls and N = n + k h classical calls, and touches at most s = j k q + N points on a branch.
The rules on collisions and hash chains are in HashChainRules, and the two additive rules in Squared and Tell. HideBy
goes one way under a relay, and HideOn both ways. Both need a set that is hidden statistically (Hide.Hidden). Quantum.Textbook restates these rules in the form of the papers. -/
noncomputable section
namespace Quantum
open Classical Common
/-- A claim on each adversary with no input and its counts. -/
def Each (α : Type) (P : {Q : Type} → {R : Q → Type} → (Q → Bool) → Prog Q R α → (j q d h : ℝ) → Prop) : Prop :=
  ∀ (Q : Type) (R : Q → Type) (A : Attacker Unit Q R α) o (j q d h : ℕ), A.Caps o j q d h → P o (A.shadow ()) j q d h
/-- One-way to hiding, after Ambainis, Hamburg and Unruh (Crypto 2019, Theorem 3), with classical calls counted apart. -/
def HideBy : Prop := ∀ α, Each α fun o p j q d h => ∀ (k n : ℕ) (μ : ℝ),
  Hide.ResistsBy o p k n μ (2 * √(j * k * d * q * μ)) ((n + k * h) * μ)
/-- Both ways, on sets of whole stems, where a routine reads at most j stems. From the same theorem. h counts classical
calls, and not stems. -/
def HideOn : Prop := ∀ (Q α : Type) (R : Q → Type) (A : Attacker Unit Q R α) o stem (j q d h : ℕ) (μ : ℝ),
  A.Meets o (Stems o stem · [] j) q d h → let D := Hide.playerLaw o (A.shadow ())
  ∀ (Z : Type) (V : Z → Type) (C : Hide.Host R R V) out, C.Ok → (∀ s p, C.hit s (stem p) = C.hit s p) → Hide.Hidden C μ → ∀ b,
    Near (Hide.chance C b D out) (Hide.chance C (!b) D out) (2 * √(j * d * q * μ)) (h * μ)
/-- Search for a rare value, as one use of one-way to hiding. Lemma 2 of Ambainis, Hamburg and Unruh has the same leading term. -/
def SearchRule : Prop := ∀ α, Each α fun o p j q d h => ∀ (k n : ℕ) (ε : ℝ),
  Search.Resists o p k n ε ((√((n + k * h) * ε) + 2 * √(j * k * d * q * ε)) ^ 2)
/-- Adaptive reprogramming. The first value is that of Grilo, Hövelmanns, Hülsing and Majenz (Asiacrypt 2021, Theorem 1).
The second has no factor for the number m of points. Liao, Ge, Xue and Zhou (ePrint 2025/1998, Theorem 7, as quoted by
Jaeger, arXiv 2511.16009, section 4.3) give this shape as sqrt(8 s P). The constant here is 1. -/
def ReprogramRule : Prop := Each Bool fun o p j q _ h => ∀ (k n m : ℕ) (P : ℝ), 0 ≤ P → let s := j * k * q + (n + k * h)
  Reprogram.Resists o p k n m P (min (√(m * s * P) + s * P / 2) (√(s * P) + 2 * s * P))
/-- Reprogramming of lists of points, in root form. Sets caps each path, so the run with each reprogrammed cell projected
on its uniform state loses at most s m ε. -/
def ReprogramManyRule : Prop := Each Bool fun o p j q _ h => ∀ (k n m : ℕ) (ε : ℝ), 0 ≤ ε → let s := j * k * q + (n + k * h)
  ReprogramMany.Resists o p k n m ε √(s * m * ε) (s * m * ε)
/-- Small-range distributions, after Zhandry (thesis, 2015, Theorems 4.16 and 7.2). -/
def SmallRangeRule : Prop := Each Bool fun o p j q _ h => ∀ k n M : ℕ, 0 < M →
  SmallRange.Resists o p k n M 0 (Real.pi ^ 2 * (2 * j * k * q + (n + k * h)) ^ 3 / (3 * M))
end Quantum
