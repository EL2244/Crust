import Mathlib
/-!
# Accepting a block in one hop costs a list of signatures

In Simplex a leader proposes a block, each validator sends a vote on it, and a node accepts the block once a quorum
of `T` validators has voted. With threshold BLS the votes are short. With stock ML-DSA a node reads signatures of
3,309 bytes. This file asks from how many validators a node must read a new signature, and how many bits that takes.

**The model** is one view, seen from one honest node `P` that is not the leader `l`. All coins, keys, states and the
traffic that does not depend on the block are fixed by a draw `ω`. In the *calm run* every validator gets the
proposal, and `sent ω i` is what validator `i` then gets through to `P` by a fixed time, with times of arrival. Until
that time nobody but `P` receives a message that depends on the block from anyone but the leader: this is *one hop*.
So the network can also hold the proposal to the peers outside a set `K` until after the fixed time, and the
validators of `K` send what they send in the calm run (`onlyFrom`).
-/
noncomputable section
namespace LowerBounds.Votes.OneHop
open Classical Finset
open scoped ENNReal

/-- One view at the node `P`. `accepts ω inbox` says that `P` accepts the block in time when it receives `inbox i`
from each validator `i`. `recovers ω i msgs` stands for the set of new signatures of `i` that `P` can compute from `msgs`. It is any function,
so the counts of peers hold for short votes too. -/
structure View (N : ℕ) (Ω Msg Sig : Type) where
  P : Fin N
  l : Fin N
  ne : P ≠ l
  μ : PMF Ω
  sent : Ω → Fin N → List (ℕ × Msg)
  accepts : Ω → (Fin N → List (ℕ × Msg)) → Prop
  recovers : Ω → Fin N → List (ℕ × Msg) → Finset Sig

variable {N : ℕ} {Ω Msg Sig : Type} (V : View N Ω Msg Sig)

/-- The chance of an event. -/
def View.Pr (E : Ω → Prop) : ℝ≥0∞ := V.μ.toOuterMeasure {ω | E ω}

/-- The validators other than `P` and the leader. -/
def View.peers : Finset (Fin N) := univ \ {V.P, V.l}

/-- What `P` receives when, among its peers, only those of `K` are shown the block. -/
def View.onlyFrom (K : Finset (Fin N)) (ω : Ω) : Fin N → List (ℕ × Msg) :=
  fun i => if i ∈ V.peers ∧ i ∉ K then [] else V.sent ω i

/-- **The class.** The node reads a peer through new signatures alone: if a peer's messages yield none, the node
accepts without them as well. -/
def View.ReadsSignatures : Prop :=
  ∀ ω inbox, ∀ i ∈ V.peers, inbox i = V.sent ω i → V.recovers ω i (inbox i) = ∅ →
    V.accepts ω inbox → V.accepts ω (Function.update inbox i [])

/-- **Safety.** If `P`, the leader and the peers that were shown the block number fewer than `T`, the node accepts
with chance at most `ε`. Delays alone make these runs, which Lean takes as given. -/
def View.Safe (T : ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ K ⊆ V.peers, K.card + 2 < T → V.Pr (fun ω => V.accepts ω (V.onlyFrom K ω)) ≤ ε

/-- The peers from which `P` recovers a new signature in the calm run. -/
def View.signers (ω : Ω) : Finset (Fin N) := V.peers.filter fun i => V.recovers ω i (V.sent ω i) ≠ ∅

/-- **The count.** A safe node of the class accepts in the calm run with new signatures from fewer than `T - 2` peers
with chance at most `C(N - 2, T - 3) ε`. At `N = 3f + 1` and `T = 2f + 1` it needs `2f - 1` of them. -/
def ClaimCount : Prop :=
  ∀ (N : ℕ) (Ω Msg Sig : Type) (V : View N Ω Msg Sig) (T : ℕ) (ε : ℝ≥0∞), 3 ≤ T → T ≤ N → V.ReadsSignatures →
    V.Safe T ε →
    V.Pr (fun ω => V.accepts ω (V.sent ω) ∧ (V.signers ω).card < T - 2) ≤ (N - 2).choose (T - 3) * ε

/-- The node accepts in one hop whichever `f` peers fall silent, but for a chance `η`, as under BLS. -/
def View.Live (f : ℕ) (η : ℝ≥0∞) : Prop :=
  ∀ F ⊆ V.peers, F.card = f → V.Pr (fun ω => ¬ V.accepts ω (V.onlyFrom (V.peers \ F) ω)) ≤ η

/-- **Every peer.** At `N = 3f + 1`, a safe node of the class that bears any `f` silent peers recovers a new signature
from any given peer in the calm run, but for a chance `ε + η`. -/
def ClaimEach : Prop :=
  ∀ (N : ℕ) (Ω Msg Sig : Type) (V : View N Ω Msg Sig) (f : ℕ) (ε η : ℝ≥0∞), N = 3 * f + 1 → 1 ≤ f → V.ReadsSignatures →
    V.Safe (2 * f + 1) ε → V.Live f η → ∀ j ∈ V.peers, V.Pr (fun ω => j ∉ V.signers ω) ≤ ε + η

/-- **Coding.** Fix all else. Let `r` signatures be drawn independently, each value with chance at most `p`. Any code
for them that takes at most `M` values is decoded rightly with chance at most `M p^r`. -/
def ClaimCode : Prop :=
  ∀ (Sig Code : Type) (r : ℕ) (μ : PMF (Fin r → Sig)) (p : ℝ≥0∞) (C : Finset Code) (enc : (Fin r → Sig) → Code)
    (dec : Code → Fin r → Sig), (∀ σ, μ σ ≤ p ^ r) →
    μ.toOuterMeasure {σ | enc σ ∈ C ∧ dec (enc σ) = σ} ≤ C.card * p ^ r

/-- The union over which `r` of `N - 2` peers and which of their `2^16` signing calls are read, over all tuples of
`r` strings with `B` bits in all, and over `2^10` attempts a call. Divided by `2^(25,600 r)` it bounds the chance that
`B` bits give `r` new ML-DSA-65 signatures on uniform nonces, in place of ExpandMask. -/
def ways (N r B : ℕ) : ℕ := (N - 2).choose r * (2 ^ 16) ^ r * (2 ^ (B + 1) * (B + r).choose r) * (2 ^ 10) ^ r

/-- **Numbers.** At 25 validators 47,890 bytes, and at 100 validators 207,590 bytes, give the `2f - 1` signatures
with chance at most `2^(-40)`. -/
def ClaimBytes : Prop :=
  ways 25 15 (8 * 47890) * 2 ^ 40 ≤ 2 ^ (25600 * 15) ∧ ways 100 65 (8 * 207590) * 2 ^ 40 ≤ 2 ^ (25600 * 65)

/-- The same for a signature from each of the `N - 2` peers: 73,400 and 312,900 bytes. -/
def ClaimBytesEach : Prop :=
  ways 25 23 (8 * 73400) * 2 ^ 40 ≤ 2 ^ (25600 * 23) ∧ ways 100 98 (8 * 312900) * 2 ^ 40 ≤ 2 ^ (25600 * 98)

end LowerBounds.Votes.OneHop
