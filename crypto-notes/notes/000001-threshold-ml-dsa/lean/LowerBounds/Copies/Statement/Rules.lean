import Mathlib
/-! # Rules that meet the shared budget, whole pieces, and majorities

These are the counting facts behind four further results on keys that serve any `T` of `N` parties. -/
namespace LowerBounds.Copies
open Finset

/-- **One mark in memory keeps the budget.** Let `n + k` processes be honest. Session `r` has the honest part `U r`, of at
least `d r + k` processes, and names the interval of length `len r` from `a r` in `[0, B)`. A process responds only if the
interval starts at or above the end of its last one. A session leaks `χ (d r)` for each unit of length, where the shares
`χ` of any sizes of sum at most `n` add up to at most 1. Then all sessions leak at most `B`. -/
def Marks : Prop :=
  ∀ (n k m B : ℕ) (U : Fin m → Finset (Fin (n + k))) (d a len : Fin m → ℕ) (χ : ℕ → ℝ),
    (∀ s : Multiset ℕ, 0 ∉ s → s.sum ≤ n → (s.map χ).sum ≤ 1) →
    (∀ r, 0 < d r ∧ d r + k ≤ #(U r) ∧ a r + len r ≤ B) →
    (∀ r r', r < r' → ¬ Disjoint (U r) (U r') → a r + len r ≤ a r') → ∑ r, χ (d r) * len r ≤ B

/-- **Windows on a circle.** Among `n` honest processes there are `⌊n X / h⌋` groups of `h` that ask no process more than `X`
times. A rule that reads only the sizes of earlier sessions, and gives one set `X` sessions, serves all of them. -/
def Windows : Prop :=
  ∀ n h X : ℕ, h ≤ n → ∃ window : Fin (n * X / h) → Finset (Fin n),
    (∀ j, #(window j) = h) ∧ ∀ x, #{j | x ∈ window j} ≤ X

/-- **Whole pieces.** The key is a sum of `m` pieces, and piece `j` is known whole to the parties `holders j` alone. Each set
of `f` parties misses some piece. If each piece has more than `e` holders, so that it outlives `e` lost memories, then some
`m` or fewer sets of `e + 1` parties are such that each set of `N - f` parties contains one of them: `m` is at least a Turán number. If
any `T` parties hold all pieces, then `C(N, f) ≤ m C(T - 1, f)`, which is `C(N, T - 1) ≤ m` at `f = T - 1`. -/
def Pieces : Prop :=
  ∀ (N f m : ℕ) (holders : Fin m → Finset (Fin N)),
    (∀ C : Finset (Fin N), #C = f → ∃ j, Disjoint C (holders j)) →
    (∀ e, (∀ j, e < #(holders j)) → ∃ F : Finset (Finset (Fin N)), #F ≤ m ∧ (∀ A ∈ F, #A = e + 1) ∧
      ∀ C : Finset (Fin N), #C = f → ∃ A ∈ F, A ⊆ Cᶜ) ∧
    ∀ T, (∀ S : Finset (Fin N), #S = T → ∀ j, ¬ Disjoint S (holders j)) → N.choose f ≤ m * (T - 1).choose f

/-- **Majorities.** If `N ≤ 2 f`, then whatever set `S` of parties runs a computation, at least half of all coalitions of `f`
parties hold at least half of `S`. So an engine that needs an honest majority serves `f = T - 1` only if `2 T ≤ N + 1`. -/
def Majority : Prop :=
  ∀ (N f : ℕ) (S : Finset (Fin N)), N ≤ 2 * f →
    N.choose f ≤ 2 * #{C ∈ powersetCard f (univ : Finset (Fin N)) | #S ≤ 2 * #(C ∩ S)}
end LowerBounds.Copies
