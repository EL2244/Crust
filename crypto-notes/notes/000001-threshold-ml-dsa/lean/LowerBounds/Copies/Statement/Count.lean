import Mathlib
/-! # Two thresholds: the tie, the collapse and the count of blocked batches

Threshold BLS is unforgeable with `f` corrupt parties for any `f < T`, and it finishes whenever `T` of the `N` parties are
live. Twin runs show that two sets that can finish one prepared nonce must share more than `f` parties. This file asks
what that tie costs, as a game between a rule and a scheduler.

The rule starts batches of prepared nonces on one message, one after the other. One consent of a party binds a whole
batch to the message, and a batch is long enough that it signs once it is finished. For each batch the rule names the
sets of parties that can finish it. The scheduler then lets a set of at least `T` parties run, and the others stay silent.
A batch is blocked while no set that can finish it lies among the parties that ran since it began. Safety must hold
under unbounded delays throughout, and only the runs in which progress is asked differ below.

The tie is a premise here. `Guess` derives it from twin runs, at a factor `C(N, f)` for static corruption. Rules are
public and draw no coins. A party that runs serves all open batches at once, as it does if each of its messages must
cover them all. With unbounded delays and separate messages, a scheduler keeps every batch blocked at `T = f + 1`. The
upper bounds also take ideal material, which any named family of sets finishes in one round. -/
namespace LowerBounds.Copies
open Finset
variable {P : Type} [DecidableEq P]

/-- The tie for material that bears `u` uses: no `u + 1` sets that can finish meet pairwise inside one set of at most `f`
parties. For `u = 1`, any two such sets share more than `f` parties. -/
def Tied (f u : ℕ) (can : Set (Finset P)) : Prop :=
  ∀ E : Fin (u + 1) → Finset P, (∀ i, E i ∈ can) → ∀ C : Finset P, #C ≤ f → ¬ Pairwise fun i j => E i ∩ E j ⊆ C

/-- A rule reads which parties ran after each earlier batch began, and names the sets that can finish the next. -/
abbrev Rule (P : Type) := List (Finset P) → Set (Finset P)

/-- In the schedule `R`, the set `R j` runs between the start of batch `j` and the start of batch `j + 1`. The first `V`
batches are all still blocked when batch `V` starts. -/
def Blocks (rule : Rule P) (R : ℕ → Finset P) (V : ℕ) : Prop :=
  ∀ i < V, ∀ E ∈ rule ((List.range i).map R), ¬ E ⊆ (Ico i V).biUnion R

/-- At least `T` parties run at each time. -/
def Live (T : ℕ) (R : ℕ → Finset P) : Prop := ∀ j, T ≤ #(R j)

/-- The parties that ran last, or all parties at the start. -/
def base [Fintype P] (h : List (Finset P)) : Finset P := h.getLastD univ

/-- The rule for bounded delays: more than `f + (n - f)/(u + 1)` of the `n` parties that ran last. -/
def quorums [Fintype P] (f u : ℕ) : Rule P := fun h => {E | E ⊆ base h ∧ f + (#(base h) - f) / (u + 1) < #E}

/-- The rule of majorities: more than `(n + f)/2` of the `n` parties that ran last. -/
def majorities [Fintype P] (f : ℕ) : Rule P := fun h => {E | E ⊆ base h ∧ #(base h) + f < 2 * #E}

/-- ROAST's rule: all parties that ran last. -/
def roast [Fintype P] (f : ℕ) : Rule P := fun h => {E | E = base h ∧ f < #E}

/-- **No nonce serves every quorum.** All sets of `T` parties can finish one single-use nonce only if `f + N < 2 T`. At
`N = 3 a + 1` and `T = 2 a + 1` this asks for `f ≤ a`, where threshold BLS bears `f = 2 a`. -/
def AllQuorums : Prop :=
  ∀ N T f : ℕ, T ≤ N → (Tied f 1 {E : Finset (Fin N) | #E = T} ↔ f + N < 2 * T)

/-- **The collapse.** Any `T` live parties split into `T / (T - f)` blocks such that all blocks but one hold at most `f`
parties. When the others stay silent, the blocks form a signer in which all but one may be corrupt. -/
def Collapse : Prop :=
  ∀ (P : Type) [DecidableEq P] (L : Finset P) (f : ℕ), f < #L →
    ∃ block : P → Fin (#L / (#L - f)), ∀ b, #{x ∈ L | block x ≠ b} ≤ f

/-- **With bounded delays the count is a logarithm.** A party that misses a deadline counts as silent for good, so the
running sets shrink. Against every tied rule the scheduler blocks `V` batches if `(u + 1)^V (T - f) ≤ N - f`, and the
tied rule `quorums` allows no more. So the value is the integer part of `log_(u+1) ((N - f)/(T - f))`. -/
def Clocked : Prop :=
  ∀ N T f u : ℕ, f < T → T ≤ N → 0 < u →
    (∀ rule : Rule (Fin N), (∀ h, Tied f u (rule h)) → ∀ V, (u + 1) ^ V * (T - f) ≤ N - f →
      ∃ R, Live T R ∧ Antitone R ∧ Blocks rule R V) ∧
    (∀ h : List (Finset (Fin N)), Tied f u (quorums f u h)) ∧ ∀ (R : ℕ → Finset (Fin N)) V,
      Live T R → Antitone R → Blocks (quorums f u) R V → (u + 1) ^ V * (T - f) ≤ N - f

/-- **With unbounded delays, an upper bound.** Let each batch need more than `(n + f)/2` of the `n` parties that ran last
(of all parties, at first). Each blocked batch then lacks its own silent parties. At `T = f + 1` the scheduler blocks at
most `⌈(N - T)/2⌉` batches. -/
def UnclockedUpper : Prop :=
  ∀ N T f : ℕ, f < T → (∀ h : List (Finset (Fin N)), Tied f 1 (majorities f h)) ∧ ∀ (R : ℕ → Finset (Fin N)) V,
    Live T R → Blocks (majorities f) R (V + 1) → (N - f + 1) / 2 + V * ((T - f + 1) / 2) ≤ N - T

/-- A lower bound on the largest number of sets through one point, in a family of `m` subsets of `g` points: the total
size of the `m` smallest subsets, divided by `g` and rounded up. -/
def shrink (g m : ℕ) : ℕ :=
  (range (g + 1)).sup fun r => (r * m - ∑ s ∈ range r, (r - s) * g.choose s + g - 1) / g

/-- **With unbounded delays, a lower bound**, at `T = f + 1`. Against every tied rule the scheduler blocks `V` batches as
long as `V` steps of `shrink` from `2^(N - T)` stay above zero. That is 4, 6 and 13 batches at `N - T = 8`, 12 and 33,
where the upper bound gives 4, 6 and 17. -/
def UnclockedLower : Prop :=
  (∀ N f V : ℕ, f < N → 0 < (shrink (N - f))^[V] (2 ^ (N - f - 1)) → ∀ rule : Rule (Fin N),
    (∀ h, Tied f 1 (rule h)) → ∃ R, Live (f + 1) R ∧ Blocks rule R V) ∧
  0 < (shrink 9)^[4] (2 ^ 8) ∧ 0 < (shrink 13)^[6] (2 ^ 12) ∧ 0 < (shrink 34)^[13] (2 ^ 33)

/-- **If a finished unit can be rejected, halving fails on some runs.** Let each consent cover one nonce, so that a unit may finish and
give no signature. At `T = f + 1`, against every tied rule, the scheduler reaches a time `V` at which `N - T` units stand
blocked. The run gets there if each unit that finished before was rejected. The claim does not count these units, so it
gives no chance for such a run. -/
def WithRejection : Prop :=
  ∀ N f : ℕ, f < N → ∀ rule : Rule (Fin N), (∀ h, Tied f 1 (rule h)) → ∃ (R : ℕ → Finset (Fin N)) (V : ℕ) (I : Finset ℕ),
    Live (f + 1) R ∧ N - (f + 1) ≤ #I ∧
      ∀ i ∈ I, i < V ∧ ∀ E ∈ rule ((List.range i).map R), ¬ E ⊆ (Ico i V).biUnion R

/-- **If each batch needs a named party**, as a FROST session needs each of its signers, the value is `N - T`, with
bounded delays or not. The rule that meets it is ROAST's: the parties that answered last form the next session. -/
def Named : Prop :=
  ∀ N T f : ℕ, f < T → T ≤ N →
    (∀ rule : Rule (Fin N), (∀ h, ∃ x, ∀ E ∈ rule h, x ∈ E) →
      ∃ R, Live T R ∧ Antitone R ∧ Blocks rule R (N - T)) ∧
    (∀ h : List (Finset (Fin N)), Tied f 1 (roast f h) ∧ ∃ x, ∀ E ∈ roast f h, x ∈ E) ∧
      ∀ (R : ℕ → Finset (Fin N)) V, Live T R → Blocks (roast f) R V → V ≤ N - T
end LowerBounds.Copies
