import LowerBounds.Copies.Statement.Count
/-! # Secret rules

In the game of `Count`, public data name the sets of parties that can finish each batch. Here the rule may use coins and
keep these sets secret. Twin runs then give the tie only on average: for two sets fixed first that share at most `f`
parties, the mean product of their chances to finish is at most `ε`. This file shows that a scheduler which knows nothing
of the rule, and draws one uniform order of the parties, still blocks several batches with a fair chance.

All coins are drawn from a distribution `μ` on a finite set `Ω`. -/
noncomputable section
namespace LowerBounds.Copies.Secret
open Finset Classical

/-- `μ` is a distribution on the finite set `Ω`. -/
def IsDist {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) : Prop := (∀ ω, 0 ≤ μ ω) ∧ ∑ ω, μ ω = 1

/-- **Disjoint sets that seldom both finish.** Take `N ≥ 2 r` points and a random number `p X` in `[0, 1]` for each set `X`
of `r ≥ 1` points. If the mean of `p X · p X'` is at most `ε` whenever `X` and `X'` are disjoint, then the mean of `p X` for a
uniform `X` is at most `r / N + (N - 2 r + 1) ε / 2`. At `ε = 0` this is the bound of Erdős, Ko and Rado. -/
def DisjointSets : Prop :=
  ∀ (N r : ℕ) (Ω : Type) [Fintype Ω] (μ : Ω → ℝ) (p : Ω → Finset (Fin N) → ℝ) (ε : ℝ),
    0 < r → 2 * r ≤ N → IsDist μ → (∀ ω X, 0 ≤ p ω X ∧ p ω X ≤ 1) →
    (∀ X X', #X = r → #X' = r → Disjoint X X' → ∑ ω, μ ω * (p ω X * p ω X') ≤ ε) →
    (∑ X ∈ powersetCard r univ, ∑ ω, μ ω * p ω X) / N.choose r ≤ r / N + (N - 2 * r + 1) * ε / 2

section
variable {Ω S P : Type} [Fintype Ω] [DecidableEq P]

/-- The chance of the event `A`. -/
def chance (μ : Ω → ℝ) (A : Ω → Prop) : ℝ := ∑ ω with A ω, μ ω

/-- The chance of the event `A` given the value of `state`, read at the coins `ω`. -/
def given (μ : Ω → ℝ) (state : Ω → S) (A : Ω → Prop) (ω : Ω) : ℝ :=
  chance μ (fun ω' => state ω' = state ω ∧ A ω') / chance μ fun ω' => state ω' = state ω

/-- A *secret rule* is a rule for each value of the coins, which include all later coins of the parties. The set `F`
*finishes* the batch that starts after the history `h` if it holds a set that the rule names. -/
def Finishes (rule : Ω → Rule P) (h : List (Finset P)) (F : Finset P) (ω : Ω) : Prop := ∃ E ∈ rule ω h, E ⊆ F

/-- **The tie on average.** Let `state h` be any function of the coins, such as the parties' states when the batch after
`h` starts. For two sets that share at most `f` parties, the mean product of their chances to finish, given the state, is at
most `ε`. If the state is all coins, this says that both sets finish with chance at most `ε`. -/
def TiedOnAverage (μ : Ω → ℝ) (rule : Ω → Rule P) (state : List (Finset P) → Ω → S) (f : ℕ) (ε : ℝ) : Prop :=
  ∀ h F F', #(F ∩ F') ≤ f →
    ∑ ω, μ ω * (given μ (state h) (Finishes rule h F) ω * given μ (state h) (Finishes rule h F') ω) ≤ ε
end

/-- The chance that the first `j` batches are all blocked, when the scheduler draws a uniform order `σ` of the parties, apart
from the coins of the rule, and plays the schedule `R σ`. The number `σ x` is the place of party `x` in the order. -/
def blockedChance {N : ℕ} {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (rule : Ω → Rule (Fin N))
    (R : Equiv.Perm (Fin N) → ℕ → Finset (Fin N)) (j : ℕ) : ℝ :=
  (∑ σ, chance μ fun ω => Blocks (rule ω) (R σ) j) / N.factorial

/-- The scheduler for bounded delays stops parties for good, in the order `σ`. With `g = N - f`, the last `f + ⌊g / 2^(k+1)⌋`
parties run after batch `k` has started, for the first `j` batches. -/
def halving {N : ℕ} (f j : ℕ) (σ : Equiv.Perm (Fin N)) (k : ℕ) : Finset (Fin N) :=
  {x | N - f - (N - f) / 2 ^ min (k + 1) j ≤ σ x}

/-- **Secret rules, bounded delays.** Let `1 ≤ f < T ≤ N` and `2^j (T - f) ≤ g = N - f`, so that `j` may be the count of the
public game. The halving scheduler keeps `T` parties live and stops parties for good. With `g_k = ⌊g / 2^k⌋`, it blocks `j`
batches with chance at least `1 - ∑ (g_k - g_(k+1)) / (f + g_k) - j (f + 1) ε / 2`, and the sum is at most `(N - T) / T`. -/
def BoundedDelays : Prop :=
  ∀ N T f j : ℕ, 0 < f → f < T → T ≤ N → 2 ^ j * (T - f) ≤ N - f →
    let g : ℕ → ℕ := fun k => (N - f) / 2 ^ k
    let loss : ℝ := ∑ k ∈ range j, ((g k : ℝ) - g (k + 1)) / (f + g k)
    (∀ σ : Equiv.Perm (Fin N), Live T (halving f j σ) ∧ Antitone (halving f j σ)) ∧ loss ≤ (N - T) / T ∧
    ∀ (Ω S : Type) [Fintype Ω] (μ : Ω → ℝ) (rule : Ω → Rule (Fin N)) (state : List (Finset (Fin N)) → Ω → S) (ε : ℝ),
      IsDist μ → TiedOnAverage μ rule state f ε → 1 - loss - j * (f + 1) * ε / 2 ≤ blockedChance μ rule (halving f j) j

/-- The scheduler for unbounded delays. The first `f` parties in the order `σ` always run. After batch `k` has started, the
next `d` parties that have not yet run join them for that stage alone, for the first `j` batches. -/
def unused {N : ℕ} (f d j : ℕ) (σ : Equiv.Perm (Fin N)) (k : ℕ) : Finset (Fin N) :=
  {x | σ x < f ∨ f + min k (j - 1) * d ≤ σ x ∧ σ x < f + (min k (j - 1) + 1) * d}

/-- **Secret rules, unbounded delays.** Let `f < T ≤ N`, put `g = N - f` and `d = T - f`, and let `2 j d ≤ g`. The scheduler
that runs unused parties keeps `T` parties live, and it blocks `j` batches with chance at least
`1 - ∑ (j - i) d / (g - i d) - j g ε / 2`, where the sum runs over `i < j`. -/
def UnboundedDelays : Prop :=
  ∀ N T f j : ℕ, f < T → T ≤ N → 2 * j * (T - f) ≤ N - f →
    let loss : ℝ := ∑ i ∈ range j, (j - i : ℝ) * (T - f) / (N - f - i * (T - f))
    (∀ σ : Equiv.Perm (Fin N), Live T (unused f (T - f) j σ)) ∧
    ∀ (Ω S : Type) [Fintype Ω] (μ : Ω → ℝ) (rule : Ω → Rule (Fin N)) (state : List (Finset (Fin N)) → Ω → S) (ε : ℝ),
      IsDist μ → TiedOnAverage μ rule state f ε →
      1 - loss - j * (N - f) * ε / 2 ≤ blockedChance μ rule (unused f (T - f) j) j

/-- **At the thresholds of BLS**, with `ε ≤ 2^-20`. At 17 of 25 with 16 corrupt, 3 batches are blocked with chance at least
0.64 under bounded delays and 0.27 under unbounded ones. At 67 of 100 with 66 corrupt, 5 batches are blocked with chance at
least 0.62 under bounded delays, and 7 batches with chance at least 0.12 under unbounded ones. The first scheduler serves
under unbounded delays too, so the second adds only more batches. -/
def AtBLS : Prop :=
  ∀ (Ω S : Type) [Fintype Ω] (μ : Ω → ℝ) (ε : ℝ), IsDist μ → ε ≤ 1 / 2 ^ 20 →
    (∀ (rule : Ω → Rule (Fin 25)) (state : List (Finset (Fin 25)) → Ω → S), TiedOnAverage μ rule state 16 ε →
      0.64 ≤ blockedChance μ rule (halving 16 3) 3 ∧ 0.27 ≤ blockedChance μ rule (unused 16 1 3) 3) ∧
    ∀ (rule : Ω → Rule (Fin 100)) (state : List (Finset (Fin 100)) → Ω → S), TiedOnAverage μ rule state 66 ε →
      0.62 ≤ blockedChance μ rule (halving 66 5) 5 ∧ 0.12 ≤ blockedChance μ rule (unused 66 1 7) 7
end LowerBounds.Copies.Secret
