import Mathlib
/-!
# One hop on a network

`LowerBounds.Votes.OneHop` takes as given that the network can show a block to a set `K` of validators alone. This file
models the network and proves it, so that safety is assumed only as a property of runs.

**The model.** Time runs in steps. At each step every party sends one batch of messages, which may be empty, to every
other party. A *schedule* fixes ahead when each batch arrives, and any delay is allowed. All parties are honest and
run deterministic code on a draw `ω` of keys, coins and states, and on the batches that have reached them. The leader
`l` sends its *proposal* to `y` at a time `start y` that is fixed ahead: its batches to `y` depend on the block from
then on, and not before. A party is *informed* once a proposal, or a batch from an informed party, has reached it. We watch one node
`P` up to a fixed time `D`. The *calm run* is the run under a given schedule `calm`.

The claims ask `OneHop` of the calm run: no second hop lands by `D`. That holds for nearly equal delays. Where a validator
sits much nearer the leader than the peers are to `P`, it fails, and the counts say nothing. `recovers` is any function,
so the counts of peers hold for short votes too; signatures enter through `new` and `Spread` in `Statement/Bits.lean`.
Ways out are votes that count on their links, keys that another peer forwards, and proofs of holding a signature. Votes
sent ahead under encryption escape the count of bits, and not the count of peers.
-/
noncomputable section
namespace LowerBounds.Votes.Network
open Classical Finset
open scoped ENNReal

/-- The batch that `x` sends to `y` at time `t` arrives at time `arr t x y`. -/
structure Schedule (N : ℕ) where
  arr : ℕ → Fin N → Fin N → ℕ
  later : ∀ t x y, t < arr t x y

/-- What a party holds: for each time of sending and each sender, the batch with its time of arrival, if it has come. -/
abbrev Inbox (N : ℕ) (Msg : Type) := ℕ → Fin N → Option (ℕ × Msg)

/-- One view of a chain. `code ω x t v y` is the batch that `x` sends to `y` at time `t` when it holds `v`.
`voted ω x v` says that `x` has voted for the block when it holds `v`, and `accepts ω v` that `P` has accepted it.
`recovers ω i w` is the set of new signatures of `i` that `P` computes from the batches `w` of `i`. -/
structure Chain (N : ℕ) (Ω Msg Sig : Type) where
  P : Fin N
  l : Fin N
  ne : P ≠ l
  μ : PMF Ω
  start : Fin N → ℕ
  D : ℕ
  calm : Schedule N
  code : Ω → Fin N → ℕ → Inbox N Msg → Fin N → Msg
  voted : Ω → Fin N → Inbox N Msg → Prop
  accepts : Ω → Inbox N Msg → Prop
  recovers : Ω → Fin N → (ℕ → Option (ℕ × Msg)) → Finset Sig

variable {N : ℕ} {Ω Msg Sig : Type} (C : Chain N Ω Msg Sig)

/-- The run under a schedule: the batch that `x` sends to `y` at time `t`. It is `code` applied to `inbox` below. -/
def Chain.sends (S : Schedule N) (ω : Ω) (t : ℕ) (x y : Fin N) : Msg :=
  C.code ω x t (fun s z => if _h : z ≠ x ∧ S.arr s z x ≤ t then some (S.arr s z x, Chain.sends S ω s z x) else none) y
termination_by t
decreasing_by exact (S.later s z x).trans_le _h.2

/-- What `x` holds at time `t`: the batches of the other parties that have arrived. -/
def Chain.inbox (S : Schedule N) (ω : Ω) (t : ℕ) (x : Fin N) : Inbox N Msg :=
  fun s z => if z ≠ x ∧ S.arr s z x ≤ t then some (S.arr s z x, C.sends S ω s z x) else none

/-- By time `t` the party `y` has received a proposal or a later batch of the leader, or a batch whose sender was
informed when it sent it. -/
inductive Chain.Informed (S : Schedule N) : ℕ → Fin N → Prop
  | proposal {s t y} : y ≠ C.l → C.start y ≤ s → S.arr s C.l y ≤ t → Informed S t y
  | relay {s t x y} : Informed S s x → x ≠ y → S.arr s x y ≤ t → Informed S t y

/-- The chance of an event. -/
def Chain.Pr (E : Ω → Prop) : ℝ≥0∞ := C.μ.toOuterMeasure {ω | E ω}

/-- The validators other than `P` and the leader. -/
def Chain.peers : Finset (Fin N) := univ \ {C.P, C.l}

/-- What `P` holds at time `D` in the calm run. -/
def Chain.seen (ω : Ω) : Inbox N Msg := C.inbox C.calm ω C.D C.P

/-- The batches in `v` that `i` sent after its proposal, that is, once it was informed in the calm run. -/
def Chain.late (i : Fin N) (v : Inbox N Msg) : ℕ → Option (ℕ × Msg) :=
  fun s => if C.Informed C.calm s i then v s i else none

/-- The inbox `v` without the batches that the parties of `W` sent after their proposals. -/
def Chain.without (W : Finset (Fin N)) (v : Inbox N Msg) : Inbox N Msg :=
  fun s i => if i ∈ W ∧ C.Informed C.calm s i then none else v s i

/-- **One hop.** In the calm run no second hop lands by time `D`: once a party other than `P` has received a batch from
an informed party other than the leader, nothing that it sends arrives in time. This holds if nobody but `P` receives
such a batch before `D`. It also holds if all delays equal `Δ`, the proposals leave at time 0 and `D < 3Δ`. -/
def Chain.OneHop : Prop :=
  ∀ s t x y z, C.Informed C.calm s x → x ≠ C.l → y ≠ C.P → y ≠ x → C.calm.arr s x y ≤ t → C.D < C.calm.arr t y z

/-- Nobody but the leader knows the block ahead: in every run, any other party votes for it only once it is informed. -/
def Chain.VotesInformed : Prop :=
  ∀ S ω x, x ≠ C.l → C.voted ω x (C.inbox S ω C.D x) → C.Informed S C.D x

/-- **Safety.** Under a schedule in which fewer than `T` parties have voted for the block at time `D`, whatever the
draw, `P` has accepted it with chance at most `ε`. -/
def Chain.Safe (T : ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ S, (∀ ω, #{x | C.voted ω x (C.inbox S ω C.D x)} < T) → C.Pr (fun ω => C.accepts ω (C.inbox S ω C.D C.P)) ≤ ε

/-- **The class.** The node reads a peer through new signatures alone: if the batches that a peer sent after its
proposal yield none, the node accepts without them as well. -/
def Chain.ReadsSignatures : Prop :=
  ∀ ω v, ∀ i ∈ C.peers, C.late i v = C.late i (C.seen ω) → C.recovers ω i (C.late i v) = ∅ →
    C.accepts ω v → C.accepts ω (C.without {i} v)

/-- The peers from which `P` recovers a new signature in the calm run. -/
def Chain.signers (ω : Ω) : Finset (Fin N) := {i ∈ C.peers | C.recovers ω i (C.late i (C.seen ω)) ≠ ∅}

/-- The node accepts in one hop whichever `f` peers fall silent at their proposals, but for a chance `η`. -/
def Chain.Live (f : ℕ) (η : ℝ≥0∞) : Prop :=
  ∀ F ⊆ C.peers, F.card = f → C.Pr (fun ω => ¬ C.accepts ω (C.without F (C.seen ω))) ≤ η

/-- **The network makes the run for `K`.** For each set `K` of peers, one schedule, fixed ahead, informs nobody but
`K` and `P` by time `D`, and leaves `P` with what it holds in the calm run, less what the other peers sent after their
proposals. -/
def ClaimRuns : Prop :=
  ∀ (N : ℕ) (Ω Msg Sig : Type) (C : Chain N Ω Msg Sig), C.OneHop → ∀ K ⊆ C.peers, ∃ S : Schedule N,
    (∀ y, C.Informed S C.D y → y ∈ K ∨ y = C.P) ∧
    ∀ ω, C.inbox S ω C.D C.P = C.without (C.peers \ K) (C.seen ω)

/-- **Theorem 1 of proofs/lower-bounds/votes.md.** A safe node of the class accepts in one hop with new signatures from fewer than `T - 2`
peers with chance at most `C(N - 2, T - 3) ε`. -/
def ClaimCount : Prop :=
  ∀ (N : ℕ) (Ω Msg Sig : Type) (C : Chain N Ω Msg Sig) (T : ℕ) (ε : ℝ≥0∞), 3 ≤ T → T ≤ N →
    C.OneHop → C.VotesInformed → C.Safe T ε → C.ReadsSignatures →
    C.Pr (fun ω => C.accepts ω (C.seen ω) ∧ (C.signers ω).card < T - 2) ≤ (N - 2).choose (T - 3) * ε

/-- **Its corollary.** At `N = 3f + 1` and `T = 2f + 1`, a node that also bears any `f` silent peers recovers a new
signature from any given peer in the calm run, but for a chance `ε + η`. -/
def ClaimEach : Prop :=
  ∀ (N : ℕ) (Ω Msg Sig : Type) (C : Chain N Ω Msg Sig) (f : ℕ) (ε η : ℝ≥0∞), N = 3 * f + 1 → 1 ≤ f →
    C.OneHop → C.VotesInformed → C.Safe (2 * f + 1) ε → C.ReadsSignatures → C.Live f η →
    ∀ j ∈ C.peers, C.Pr (fun ω => j ∉ C.signers ω) ≤ ε + η

end LowerBounds.Votes.Network
