import Mathlib
/-! # A hybrid against solvers that may abstain

A reduction from forgery to a decision problem names the second of two games if the forger wins, and has nothing to say
otherwise. The measure of Micciancio and Walter (ePrint 2018/077, Definition 10) lets a solver abstain. A price of a
decision problem that is read in this measure bounds `abstains` and not the gap between the two chances. One step from a
game that nobody wins then costs a bit, and a hybrid of `L` steps costs the factor `L ^ 2`, at every size of the chances. -/
noncomputable section
namespace Common.Ladder

/-- The advantage of the solver that names the second game on a win and abstains otherwise, where a win has the chance
`p` in the first game and `p'` in the second, and a fair bit picks the game: the chance of an answer, times the square
of `2 β - 1` for the chance `β` that an answer is right. If no game is ever won, the value is 0. -/
def abstains (p p' : ℝ) : ℝ := if p + p' = 0 then 0 else (p + p') / 2 * (2 * (p' / (p + p')) - 1) ^ 2
/-- **A hybrid.** If each of `L` steps has an advantage of at most `a`, the root of the chance of a win grows by at most
`√(2 a)` a step. From a first game that is never won, the last is won with chance at most `2 L² a`. -/
def AbstainHybrid : Prop := ∀ (L : ℕ) (p : ℕ → ℝ) (a : ℝ), (∀ i, 0 ≤ p i) →
  (∀ i < L, abstains (p i) (p (i + 1)) ≤ a) → p L ≤ (√(p 0) + L * √(2 * a)) ^ 2
/-- **The square is needed.** The chances `i² a` keep each step within `a`, so no bound under `L² a` follows. -/
def AbstainTight : Prop := ∀ (a : ℝ), 0 ≤ a → ∀ i : ℕ, abstains (i ^ 2 * a) ((i + 1) ^ 2 * a) ≤ a
end Common.Ladder
