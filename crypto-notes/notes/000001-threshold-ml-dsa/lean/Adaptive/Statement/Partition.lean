import Mathlib

/-!
# Splitting a win into cells, and tests under late corruptions

A proof may split the adversary's win into disjoint events (by the final corrupt set, or by a
party that is never corrupted) and treat each cell by a chain of games of its own. The first
claim says what each kind of step costs when the cells are added up again.
-/

namespace Adaptive

open Finset

/-- **Partition.** Let `p π` and `p' π` be the chances of the win within the cell `π` in two games.
A ratio step costs nothing, an additive step pays each cell, a Rényi step of order `a` pays the
`a`-th root of the number of cells, and a step on square roots adds its errors in the 2-norm.
With one cell for each set of 66 among 100 parties there are `2 ^ 88.9` cells. An additive step
pays all of that, and a Rényi step pays `2 ^ 44.5` at order 2 and `2 ^ 0.17` at order 512. -/
def PartitionClaim : Prop :=
  ∀ (ι : Type) [Fintype ι] (p p' ε : ι → ℝ), (∀ π, 0 ≤ p π) → (∀ π, 0 ≤ p' π) →
    (∀ F : ℝ, (∀ π, p π ≤ F * p' π) → ∑ π, p π ≤ F * ∑ π, p' π) ∧
    ((∀ π, p π ≤ p' π + ε π) → ∑ π, p π ≤ ∑ π, p' π + ∑ π, ε π) ∧
    (∀ R a : ℝ, 0 ≤ R → 1 < a → (∀ π, p π ≤ (R * p' π) ^ ((a - 1) / a)) →
      ∑ π, p π ≤ (Fintype.card ι : ℝ) ^ (1 / a) * (R * ∑ π, p' π) ^ ((a - 1) / a)) ∧
    ((∀ π, 0 ≤ ε π) → (∀ π, √(p π) ≤ √(p' π) + ε π) →
      √(∑ π, p π) ≤ √(∑ π, p' π) + √(∑ π, ε π ^ 2))

/-- **Tests and late corruptions.** `bad K` is the set of coins on which a test passes although the
data at the parties `K` are false. It has at most `e` elements for each `K`. After the coin is
open, the adversary removes the parties `pick ω`, at most `k` of the honest set `H`. The coins that
are bad for the parties that remain number at most `e` times the number of such choices.
That number is `2 ^ 14.7` for 7 of 16 parties, `2 ^ 64.9` for 32 of 66 and `2 ^ 100.0` for 66 of
100, so the test needs at most that many more bits of soundness. -/
def LateTestClaim : Prop :=
  ∀ (Party Ω : Type) [DecidableEq Party] [Fintype Ω] [DecidableEq Ω] (H : Finset Party) (k e : ℕ)
    (bad : Finset Party → Finset Ω) (pick : Ω → Finset Party),
    (∀ K, (bad K).card ≤ e) → (∀ ω, pick ω ⊆ H ∧ (pick ω).card ≤ k) →
    (univ.filter fun ω => ω ∈ bad (H \ pick ω)).card ≤
      e * ∑ j ∈ range (k + 1), H.card.choose j

end Adaptive
