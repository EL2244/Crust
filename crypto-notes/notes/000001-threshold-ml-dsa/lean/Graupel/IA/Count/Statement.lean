import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Union
/-! # How many signer sets can end in a verdict

A coordinator chooses signer sets among `N` parties, one after another. A *session* is one signer set, from its
choice until the coordinator chooses the next set. It spans many batches and signing attempts, and one session runs at
a time. A session may end in one or more *verdicts*. A verdict names or strikes one party, or it *marks* a pair of
parties. This folder bounds the number of sessions that end in a verdict when the coordinator leaves out the parties
that earlier verdicts point to.

The claims are counts on finite sets, with no probability and no link to the signing protocol. They have four limits.
* That verdicts are sound is a premise. No honest party is named or struck, and every mark holds a corrupt party.
* A session that fails with no verdict is not counted, and nothing here bounds the number of such sessions.
* A run is the memory of one coordinator. The count starts again when the verdicts are lost, as after a restart.
* The lower bound covers deterministic rules, with the corrupt set fixed after the run.

The first claim is a lemma on set systems on which the bound rests. -/
namespace Graupel.IA

/-- **Skew pairs.** Take sets `A 0, …, A (k-1)` of one or two points and sets `B 0, …, B (k-1)` of at most `b` points,
such that each `A i` is disjoint from its own `B i` and meets every later `B j`. Then `k` is at most
`(b + 2).choose 2`. -/
def SkewPairs : Prop :=
  ∀ (V : Type) [DecidableEq V] (b k : ℕ) (A B : Fin k → Finset V),
    (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 2) → (∀ i, (B i).card ≤ b) →
    (∀ i, Disjoint (A i) (B i)) → (∀ i j, i < j → (A i ∩ B j).Nonempty) →
    k ≤ (b + 2).choose 2

/-- A run of one coordinator among `N` parties. For each session `s`, `out s` is the set of parties left out (the
signer set is the rest), `away s` is the set of parties that are unreachable when the coordinator chooses the signer
set, and `verdict s` is the list of verdicts that the session ends in, each a set of one or two parties. The list is
empty when the session ends with no verdict, whether it signed or failed. A party that the coordinator must leave out
for a reason other than a verdict counts as unreachable. -/
structure Run (N : ℕ) where
  out : ℕ → Finset (Fin N)
  away : ℕ → Finset (Fin N)
  verdict : ℕ → List (Finset (Fin N))

/-- The parties that a list of verdicts names or strikes: the union of its verdicts of one party. -/
def struck {N : ℕ} (l : List (Finset (Fin N))) : Finset (Fin N) :=
  (l.filter fun A => A.card = 1).foldr (· ∪ ·) ∅

/-- One verdict `M` is offered to the list of marks `L`, where `X` is the set of named parties. It joins the end of
the list when it is a mark that meets no listed mark and no named party. -/
def offer {N : ℕ} (X : Finset (Fin N)) (L : List (Finset (Fin N))) (M : Finset (Fin N)) : List (Finset (Fin N)) :=
  if M.card = 2 ∧ (∀ E ∈ L, Disjoint M E) ∧ Disjoint M X then L ++ [M] else L

namespace Run
variable {N : ℕ} (r : Run N)

/-- The parties named or struck in the sessions before session `s`. -/
def named (s : ℕ) : Finset (Fin N) := (Finset.range s).biUnion fun t => struck (r.verdict t)

/-- The list of marks that the coordinator keeps before session `s`, oldest first. When session `s` left out every
mark that was listed before it, its marks are offered to the list one after another. Its names and strikes take effect
first, so the named parties are those of the sessions up to `s` itself. When session `s` did not leave out the whole
list, the list stays as it is. -/
def marks : ℕ → List (Finset (Fin N))
  | 0 => []
  | s + 1 =>
    if ∀ E ∈ marks s, E ⊆ r.out s then (r.verdict s).foldl (offer (r.named (s + 1))) (marks s) else marks s

/-- The set `Y` meets every mark of the sessions before session `s`, listed or not. -/
def Covers (s : ℕ) (Y : Finset (Fin N)) : Prop :=
  ∀ t < s, ∀ M ∈ r.verdict t, M.card = 2 → (M ∩ Y).Nonempty

/-- The properties of the coordinator's pick for session `s` that the count uses. The pick leaves out at most `m`
parties (`card_le`), every named, struck or unreachable party (`named_sub`) and a party of every mark so far
(`covers`). It takes the longest prefix of its list that can be left out whole together with the named, struck and
unreachable parties and a cover of all marks within `m` parties, and leaves that prefix out; so every prefix that fits
in this way is left out (`holds`). How the cover of the remaining marks is chosen does not matter. -/
structure Picks (m s : ℕ) : Prop where
  card_le : (r.out s).card ≤ m
  named_sub : r.named s ∪ r.away s ⊆ r.out s
  covers : r.Covers s (r.out s)
  holds : ∀ q, (∃ Y : Finset (Fin N), Y.card ≤ m ∧ r.named s ∪ r.away s ⊆ Y ∧
    (∀ E ∈ (r.marks s).take q, E ⊆ Y) ∧ r.Covers s Y) → ∀ E ∈ (r.marks s).take q, E ⊆ r.out s

/-- What the coordinator remembers before session `s`: for each earlier session in order, the parties left out and
the verdicts. -/
def history (s : ℕ) : List (Finset (Fin N) × List (Finset (Fin N))) :=
  (List.range s).map fun t => (r.out t, r.verdict t)

end Run

/-- A verdict `A` of a session that left out `X` is sound for the corrupt set `C`: it holds one or two parties of the
signer set, and at least one of them is corrupt. So a name or a strike is a corrupt party, and a mark is a pair of
parties with a corrupt party. -/
def Sound {N : ℕ} (C X A : Finset (Fin N)) : Prop :=
  1 ≤ A.card ∧ A.card ≤ 2 ∧ Disjoint A X ∧ (A ∩ C).Nonempty

/-- The bound `a + (f - a + 2).choose 2 - 1` with `a = min (m - f) f`, for at most `m` parties left out of each
session and `f ≤ m` corrupt parties. At `f = m` the number `a` is zero, and the bound is `(m + 2).choose 2 - 1`. -/
def verdictBound (m f : ℕ) : ℕ := min (m - f) f + (f - min (m - f) f + 2).choose 2 - 1

/-- **The count.** Among `N` parties with signer sets of at least `T` parties, at most `m = N - T` parties are left
out of each session. Let `C` be the corrupt set, of `f ≤ m` parties. Assume that each of the first `n` picks follows
the coordinator's rule, that every unreachable party is corrupt, and that every verdict is sound, so that no honest
party is named or struck. Then at most `verdictBound m f` of the first `n` sessions end in a verdict. A session with
several verdicts counts once.

Soundness is a premise and is not proved here. An honest party that is struck or unreachable may be counted in `C`,
as long as `C` keeps to at most `m` parties. Sessions that fail with no verdict are not counted. The run is the
memory of one coordinator, which recalls every earlier verdict and works with one signer set at a time. -/
def Count : Prop :=
  ∀ (N T n : ℕ) (C : Finset (Fin N)) (r : Run N), 1 ≤ T → C.card ≤ N - T →
    (∀ s < n, r.Picks (N - T) s) → (∀ s < n, r.away s ⊆ C) →
    (∀ s < n, ∀ A ∈ r.verdict s, Sound C (r.out s) A) →
    ((Finset.range n).filter fun s => r.verdict s ≠ []).card ≤ verdictBound (N - T) C.card

/-- **The lower bound.** Take `N` parties and signer sets of at least `T ≥ 2` parties, so at most `m = N - T` parties
are left out of each session. A deterministic rule is told the history of the run and picks the parties to leave out
of the next session. Against any such rule there are a corrupt set of `m` parties and a run that follows the rule,
with every party reachable, in which each of the first `verdictBound m m` sessions ends in one sound mark. That
number is `(m + 2).choose 2 - 1`, and it is the bound of the count at `f = m`. So when `f = m` the coordinator's rule
can be made to reach its bound, and no deterministic rule stays below it.

The corrupt set is fixed after the run: it depends on all the picks of the rule, so the rule is known in full before
any party is corrupted. Nothing is claimed for a rule with secret coins. The claim lets the corrupt parties draw a
mark on any pair of the signer set that holds one of them. -/
def Lower : Prop :=
  ∀ (N T : ℕ) (rule : List (Finset (Fin N) × List (Finset (Fin N))) → Finset (Fin N)), 2 ≤ T → T ≤ N →
    (∀ h, (rule h).card ≤ N - T) →
    ∃ (C : Finset (Fin N)) (r : Run N), C.card = N - T ∧ (∀ s, r.out s = rule (r.history s)) ∧
      (∀ s, r.away s = ∅) ∧
      ∀ s < verdictBound (N - T) (N - T), ∃ M, r.verdict s = [M] ∧ M.card = 2 ∧ Sound C (r.out s) M

end Graupel.IA
