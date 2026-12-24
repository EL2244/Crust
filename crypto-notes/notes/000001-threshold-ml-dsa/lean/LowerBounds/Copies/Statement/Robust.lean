import LowerBounds.Copies.Statement.Twin
import LowerBounds.Copies.Statement.Count
/-! # Robust signing: long sessions, and prepared nonces across restarts

The first part asks how many sessions ROAST's rule opens when a session has several rounds. The second writes out the
worlds of twin runs for prepared nonces that must outlive restarts. -/
noncomputable section
namespace LowerBounds.Copies
open Classical Common Finset
open scoped ENNReal

/-! ## Sessions of several rounds

A session has a fixed list of parties and `R` rounds, and each round needs an answer from the whole list. Time runs in
stages. In stage `j` the scheduler holds back the messages of the parties `H j`, at most `f`, and all others answer at once.
Before each stage one session opens, on at least `N - f` parties that owe no answer. No party is corrupt. -/
section Sessions
variable {P : Type} [DecidableEq P]

/-- One stage of a session with the list `L`. The state holds the number of rounds that have ended and the parties that
owe an answer. If a held party owes one, the round goes on. If not, it ends, and the next round waits for the held
parties of the list. If the list has none, all rounds end. -/
def stage (R : ℕ) (L H : Finset P) (s : ℕ × Finset P) : ℕ × Finset P :=
  if (s.2 ∩ H).Nonempty then (s.1, s.2 ∩ H) else if (L ∩ H).Nonempty then (s.1 + 1, L ∩ H) else (s.1 + R, ∅)

/-- The state of a session that opened before stage `i`, after `n` stages. It has ended once `R` rounds have ended. -/
def session (R : ℕ) (L : Finset P) (H : ℕ → Finset P) (i : ℕ) : ℕ → ℕ × Finset P
  | 0 => (0, L)
  | n + 1 => stage R L (H (i + n)) (session R L H i n)

/-- The list of session `i`, which the rule picks from the held sets so far. -/
def listOf (rule : List (Finset P) → Finset P) (H : ℕ → Finset P) (i : ℕ) : Finset P := rule ((List.range i).map H)

/-- ROAST's rule: each list has at least `N - f` parties, and none of them owes an answer to an earlier session that has not ended. -/
def Opens (N f R : ℕ) (rule : List (Finset (Fin N)) → Finset (Fin N)) : Prop :=
  ∀ H : ℕ → Finset (Fin N), (∀ j, #(H j) ≤ f) → ∀ i, N - f ≤ #(listOf rule H i) ∧
    ∀ k < i, (session R (listOf rule H k) H k (i - k)).1 < R →
      Disjoint (listOf rule H i) (session R (listOf rule H k) H k (i - k)).2

/-- The scheduler makes `M` sessions open before one ends. -/
def Forces (N f R M : ℕ) (rule : List (Finset (Fin N)) → Finset (Fin N)) : Prop :=
  ∃ H : ℕ → Finset (Fin N), (∀ j, #(H j) ≤ f) ∧ ∀ i < M, ∀ k < i, (session R (listOf rule H k) H k (i - k)).1 < R
end Sessions

/-- **On long sessions ROAST's rule opens many sessions.** Take at most `f` radices, each at least 2, such that the sum of `r - 1` is at most `R`
and at most `N - f`, and the first is at most `N - 2 f + 1`. The scheduler forces their product in sessions. At `N = 3 f + 1`
this gives `2^min(f, R)` and `3^min(f, R/2)`, and at `N = 25` it gives 1,296 for 12 rounds and 8,748 for 19. -/
def LongSessions : Prop :=
  (∀ (N f R r : ℕ) (rs : List ℕ) (rule), Opens N f R rule → (∀ x ∈ r :: rs, 2 ≤ x) → rs.length < f →
    r + 2 * f ≤ N + 1 → ((r :: rs).map (· - 1)).sum ≤ min R (N - f) → Forces N f R (r :: rs).prod rule) ∧
  (∀ (f R : ℕ) (rule), Opens (3 * f + 1) f R rule →
    Forces (3 * f + 1) f R (2 ^ min f R) rule ∧ Forces (3 * f + 1) f R (3 ^ min f (R / 2)) rule) ∧
  (∀ rule, Opens 25 8 12 rule → Forces 25 8 12 1296 rule) ∧ ∀ rule, Opens 25 8 19 rule → Forces 25 8 19 8748 rule

/-- **With one round the count is ROAST's**: no scheduler forces more than `f + 1` sessions. -/
def OneRoundSessions : Prop := ∀ (N f M : ℕ) (rule), Opens N f 1 rule → Forces N f 1 M rule → M ≤ f + 1

/-! ## Prepared nonces across restarts

The attacker may have a process started from a stored record while the old process lives on, and more than once. A mark
on a disk that nobody can copy or roll back escapes these bounds. -/
namespace Prepared
variable {Ω K ι St In Out : Type} {ℓ : ℕ} (S : Prepared Ω K ι St In Out ℓ)

/-- The worlds that a set `U` of processes and a second set `U'` make. All other processes lie in a third. -/
def sets (U U' : Set ι) : Worlds ι (Option Bool) :=
  ⟨fun _ i => if i ∈ U then some false else if i ∈ U' then some true else none, fun _ _ _ h => h⟩

/-- What is signed when only the processes `U` run, among them `i`, with the corrupt side playing `β`. -/
def among (U : Set ι) (β : K → List (Option Out) → In) (quiet : In) (n : ℕ) (i : ι) (ω : Ω) :
    PMF (Option (Response ℓ)) := S.lone (sets U ∅) (fun k _ => β k) quiet n i ω

/-- This run signs with chance at least `φ ω`, and only on the prepared nonce. -/
def Serves (U : Set ι) (β : K → List (Option Out) → In) (quiet : In) (n : ℕ) (i : ι) (φ : Ω → ℝ≥0∞) : Prop :=
  (∀ ω, φ ω ≤ (S.among U β quiet n i ω).toOuterMeasure {r | r.isSome}) ∧
    S.Uses (sets U ∅) (fun k _ => β k) quiet n i

/-- The attacker plays `β` with the processes `U` and `β'` with `U'`. It finds the key part with chance at least `x`, less the
chance of equal challenges. -/
def Falls (U U' : Set ι) (β β' : K → List (Option Out) → In) (quiet : In) (n : ℕ) (i j : ι) (x : ℝ≥0∞) : Prop :=
  let B := fun k w => if w = some false then β k else β' k
  x ≤ S.win (sets U U') B n i j + S.clash (sets U U') B quiet n i j
end Prepared

/-- **Copies from disk.** If two disjoint sets of processes, such as two starts of each disk, both serve the nonce with
chance `φ` of mean `p`, the key part falls with chance `p²`, less the chance of equal challenges. No party need be corrupt. -/
def TwoSets : Prop :=
  ∀ (Ω K ι St In Out : Type) (ℓ n : ℕ) (S : Prepared Ω K ι St In Out ℓ) (U U' : Set ι)
    (β β' : K → List (Option Out) → In) (quiet : In) (i j : ι) (φ : Ω → ℝ≥0∞), (∀ ω, size (S.key ω) ≤ 42757) →
    Disjoint U U' → i ∈ U → j ∈ U' → S.Serves U β quiet n i φ → S.Serves U' β' quiet n j φ →
    S.Falls U U' β β' quiet n i j (mean S.start φ ^ 2)

/-- The processes of the honest parties `G`: the first one and one that restarts from the disk. The process `.inr b` holds
what is fresh on message `b`. It draws the values of the random oracle on that message as coins, and honest parties reach
it through the attacker. -/
abbrev Lives (G : Type) := G × Bool ⊕ Bool

/-- The processes that run on message `b` when the parties `D` have restarted and the parties `A` are silent. -/
def running {G : Type} (D A : Finset G) (b : Bool) : Set (Lives G) :=
  {p | match p with | .inl (x, false) => x ∉ D ∧ x ∉ A | .inl (x, true) => x ∈ D | .inr b' => b' = b}

/-- **Restarts.** Let the nonce serve message `b` with chance `φ` whenever at most `d b` of the `g` honest parties have restarted
and at most `a` are silent. For every two such runs that share no process, the key part falls with chance `p²`, less the
chance of equal challenges, and such runs exist if `g ≤ 2 a + d false + d true`. With `d` for both messages
this is the bound `g > 2 (a + d)` on attempts kept on disk. With no restart before the first use, `e` before the second,
`a = f` and `g = N - f`, it is the bound `N ≥ 3 f + e + 1`. Votes of `N - f` holders meet it (Theorem 1 (c) of proofs/lower-bounds/robust.md), by the count of
`AllQuorums` with `f + e` parties that may vote twice. -/
def Restarts : Prop :=
  ∀ (Ω K G St In Out : Type) [Fintype G] (ℓ n a : ℕ) (d : Bool → ℕ) (S : Prepared Ω K (Lives G) St In Out ℓ)
    (β : Finset G → Finset G → Bool → K → List (Option Out) → In) (quiet : In) (φ : Ω → ℝ≥0∞),
    (∀ ω, size (S.key ω) ≤ 42757) →
    (∀ D A b, #D ≤ d b → #A ≤ a → S.Serves (running D A b) (β D A b) quiet n (.inr b) φ) →
    (∀ D A D' A', #D ≤ d false → #A ≤ a → #D' ≤ d true → #A' ≤ a → Disjoint (running D A false) (running D' A' true) →
      S.Falls (running D A false) (running D' A' true) (β D A false) (β D' A' true) quiet n (.inr false) (.inr true)
        (mean S.start φ ^ 2)) ∧
    (Fintype.card G ≤ 2 * a + d false + d true → ∃ D A D' A' : Finset G, #D ≤ d false ∧ #A ≤ a ∧ #D' ≤ d true ∧ #A' ≤ a ∧
      Disjoint (running D A false) (running D' A' true))
end LowerBounds.Copies
