import Block.Statement.Composed
import Common.Ladder.Statement.Published
import Common.Ladder.Witness.Search
/-! # What the caps on calls in the figures for blocks bound

The figures for blocks have the form `k Y^p` plus added terms, and their caps of `2^180`, `2^190` and `2^200` calls and moves are the range of the added terms. They do not
bound `Y`. `Search` shows that at these caps a plain search among challenges wins SelfTargetMSIS with a chance above the added terms, as a solver of its own. `Published` prices the step from
the form with two calls of `H`, at which the figures end, to the published problem, at the count of calls that the reductions give their solvers. Lattice attacks cost
less than this search by the estimates of security/margins.md, and no claim here prices them. -/
noncomputable section
namespace Block.Range
open Common Common.Ladder

/-- The chance of the search with `2^k` calls of `H`, two for each try at the challenge `c`. -/
def searching (c : Fin 256 → ℤ) (k : ℕ) : ℝ := World.rom.stmsis65 (Search.solver c (2 ^ (k - 1)))
/-- **The search passes the added terms inside the caps.** With `2^k` calls it wins with a chance of at least `2^(k - 228)`. This reaches `2^-71` at `2^157` calls,
`1.05 * 2^-66` at `2^163`, and `2^-48`, `2^-38` and `2^-28` at the three caps. -/
def Search : Prop := Ball.Nonempty ∧ ∀ c ∈ Ball,
  (∀ k, 1 ≤ k → k ≤ 200 → (∀ a t, (Search.solver c (2 ^ (k - 1)) a t).Calls (fun _ => true) (2 ^ k)) ∧ 2 ^ k / 2 ^ 228 ≤ searching c k) ∧
  1 / 2 ^ 71 ≤ searching c 157 ∧ 1.05 / 2 ^ 66 ≤ searching c 163 ∧
  1 / 2 ^ 48 ≤ searching c 180 ∧ 1 / 2 ^ 38 ≤ searching c 190 ∧ 1 / 2 ^ 28 ≤ searching c 200
/-- `hashed` as a natural number: the calls of a solver around a forger with `n` calls and `M` moves, for one key over ideal channels. -/
def calls (n M : ℕ) : ℕ := n + 462 * M + 64 * (48 * M + 2)
/-- **The step to the published problem** is small at `2^128` calls and `2^72` moves, `2^-24` at `2^180` calls and above `1/2` at `2^180` moves. It is void from
`2^192` calls or `2^181` moves, and for lists, where a move counts 478 times, from `2^172` moves. -/
def Published : Prop := ∀ n M : ℕ, (calls n M : ℝ) = hashed n M ∧
  (n ≤ 2 ^ 128 → M ≤ 2 ^ 72 → oracleLoss (calls n M) ≤ 1.001 / 2 ^ 128) ∧ (n ≤ 2 ^ 180 → M ≤ 2 ^ 72 → oracleLoss (calls n M) ≤ 1.001 / 2 ^ 24) ∧
  (2 ^ 180 ≤ n → 1 / 2 ^ 24 ≤ oracleLoss (calls n M)) ∧ (2 ^ 180 ≤ M → 1 / 2 ≤ oracleLoss (calls n M)) ∧
  (2 ^ 192 ≤ n ∨ 2 ^ 181 ≤ M → 1 ≤ oracleLoss (calls n M)) ∧ (2 ^ 172 ≤ M → 1 ≤ oracleLoss (calls (n + M) (478 * M)))
end Block.Range
