import LowerBounds.Votes.Statement.Network
import Common.Prog
/-!
# Starved nodes lose a hop

With long votes, forwarding is long too. Corrupt validators send their votes to a few honest *holders* only. The other
honest validators, the *victims*, then hold a quorum's votes on time only if the holders pass the missing votes on at once.

**The model** is the network of `LowerBounds.Votes.Network`, with ideal votes. The vote `ν i` of party `i` is uniform and
independent of all else, and anyone may *check* whether a string is the vote of `i`. All other coins are fixed, so the
bound holds for each choice of them. One unit of time has `unit` steps. The times -1, 0, 1 and 2 of proofs/lower-bounds/votes.md are
`start`, `start + unit`, `start + 2 unit` and `start + 3 unit`. Corrupt parties run the honest code and only withhold.

The victim is on time if its output holds the whole votes of a quorum before time 2. A rule that accepts on tags, such as a
vector of MACs for every node, or on a proof, lies outside. The calm schedule already has `f` slow validators, so the
holders' traffic is that of a view with `f` slow validators and nobody withholding. Votes are ideal: uniform and checked by
an oracle.
-/
noncomputable section
namespace LowerBounds.Votes.Starved
open Classical Finset Common Network
open scoped ENNReal

/-- Answers to checks: `O i y` says that `y` is the vote of `i`. -/
abbrev Checks (N : ℕ) (Vote : Type) := Fin N → Vote → Prop

/-- The code of all parties. `code x t v a O y` is the batch that `x` sends to `y` at time `t` when it holds `v`, its
own vote is `a` and checks are answered by `O`. The batch that a party addresses to itself is its output, and `cert`
reads votes from it. `asks` lists the checks that one step makes, at most `budget x t`. A party keeps no answers, so a check counts again at each later step of
that party that uses its answer. -/
structure Rule (N : ℕ) (Vote Msg : Type) where
  code : Fin N → ℕ → Inbox N Msg → Vote → Checks N Vote → Fin N → Msg
  cert : Msg → Fin N → Option Vote
  asks : Fin N → ℕ → Inbox N Msg → Vote → Checks N Vote → Finset (Fin N × Vote)
  budget : Fin N → ℕ → ℕ
  asks_le : ∀ x t v a O, (asks x t v a O).card ≤ budget x t
  reads_asks : ∀ x t v a O O', (∀ q ∈ asks x t v a O, O q.1 q.2 ↔ O' q.1 q.2) → code x t v a O' = code x t v a O

/-- The run of any code under a schedule. -/
def run {N : ℕ} {Msg : Type} (c : Fin N → ℕ → Inbox N Msg → Fin N → Msg) (S : Schedule N) (t : ℕ) (x y : Fin N) : Msg :=
  c x t (fun s z => if _h : z ≠ x ∧ S.arr s z x ≤ t then some (S.arr s z x, run c S s z x) else none) y
termination_by t
decreasing_by exact (S.later s z x).trans_le _h.2

/-- The roles and the delays. Of `N = 3f + 1` parties, `f` are slow and `f` are corrupt. The node `v` is a victim. -/
structure Roles (N f : ℕ) where
  l : Fin N
  v : Fin N
  slow : Finset (Fin N)
  corrupt : Finset (Fin N)
  holders : Finset (Fin N)
  unit : ℕ
  start : ℕ
  calm : Schedule N
  size : N = 3 * f + 1
  card_slow : slow.card = f
  card_corrupt : corrupt.card = f
  apart : Disjoint slow corrupt
  victim : v ∉ slow ∪ corrupt ∪ holders
  unit_pos : 1 ≤ unit
  /-- every link takes at least one unit -/
  link : ∀ t x y, t + unit ≤ calm.arr t x y
  /-- nothing that a slow party sends from time -1 on lands before time 2 -/
  late : ∀ t x y, x ∈ slow → start ≤ t → start + 3 * unit ≤ calm.arr t x y

variable {N f : ℕ} {Vote Msg : Type} (R : Rule N Vote Msg) (W : Roles N f)

/-- The run on the votes `ν`, with true answers to checks. -/
def Rule.sends (S : Schedule N) (ν : Fin N → Vote) : ℕ → Fin N → Fin N → Msg :=
  run (fun x t v => R.code x t v (ν x) fun i y => y = ν i) S

/-- The attack: from time -1 on, corrupt parties serve only each other and the holders. -/
def Roles.starve : Schedule N where
  arr t x y := if x ∈ W.corrupt ∧ y ∉ W.corrupt ∪ W.holders ∧ W.start ≤ t
    then max (W.calm.arr t x y) (W.start + 3 * W.unit) else W.calm.arr t x y
  later t x y := by have := W.calm.later t x y; split_ifs <;> omega

/-- No party but the leader reads its vote before time -1, when the proposal reaches it. -/
def Rule.CastsLate : Prop := ∀ x t v a a' O, x ≠ W.l → t < W.start → R.code x t v a O = R.code x t v a' O

/-- All parties together make at most `Q` checks before time 2. -/
def Rule.ChecksAtMost (Q : ℕ) : Prop := ∑ x, ∑ t ∈ range (W.start + 3 * W.unit), R.budget x t ≤ Q

/-- The batches that the holders send to the victim from time 0 to time 1, by sender and time of sending. On links of
one unit they arrive before time 2. -/
def Rule.window (S : Schedule N) (ν : Fin N → Vote) : Fin W.unit → W.holders → Msg :=
  fun j z => R.sends S ν (W.start + W.unit + j) z W.v

/-- Under the attack, the victim's output at the last step before time 2 holds the true votes of a quorum. -/
def Rule.OnTime (ν : Fin N → Vote) : Prop :=
  2 * f + 1 ≤ #{i | R.cert (R.sends W.starve ν (W.start + 3 * W.unit - 1) W.v W.v) i = some (ν i)}

/-- **The holders cannot tell.** In the window they send under the attack what they send when nobody withholds. -/
def ClaimSame : Prop :=
  ∀ (N f : ℕ) (Vote Msg : Type) (R : Rule N Vote Msg) (W : Roles N f) (ν : Fin N → Vote),
    R.window W W.starve ν = R.window W W.calm ν

/-- **Lemma 3 of proofs/lower-bounds/votes.md.** Write the window as a string of bits in any way that can be read back. The victim is on
time while the window of the calm run has at most `B` bits with chance at most
`C(2f, f - 1) 2^(B+1) (Q + 1)^(f-1) / |Vote|^(f-1)`. -/
def ClaimBits : Prop :=
  ∀ (N f Q B : ℕ) (Vote Msg : Type) [Fintype Vote] [Nonempty Vote] (R : Rule N Vote Msg) (W : Roles N f)
    (bits : (Fin W.unit → W.holders → Msg) → List Bool), Function.Injective bits → R.CastsLate W → R.ChecksAtMost W Q →
    (unif (Fin N → Vote)).toOuterMeasure {ν | R.OnTime W ν ∧ (bits (R.window W W.calm ν)).length ≤ B} ≤
      ((2 * f).choose (f - 1) * 2 ^ (B + 1) * (Q + 1) ^ (f - 1) : ℕ) / (Fintype.card Vote ^ (f - 1) : ℕ)

/-- **Bytes.** For votes of 3,309 bytes and `2^64` checks, the bound is at most `2^(-64)` for fewer than 23,097 bytes
at `f = 8`, and for fewer than 105,616 bytes at `f = 33`. -/
def ClaimBytes : Prop :=
  ∀ row ∈ [(8, 23097), (33, 105616)],
    (2 * row.1).choose (row.1 - 1) * 2 ^ (8 * row.2 - 1 + 1) * (2 ^ 64 + 1) ^ (row.1 - 1) * 2 ^ 64 ≤
      (2 ^ (8 * 3309)) ^ (row.1 - 1)

end LowerBounds.Votes.Starved
