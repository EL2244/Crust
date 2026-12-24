import MoulinMajority.Sealed.Identify.Statement
import MoulinMajority.Model.Correct
import MoulinMajority.Model.Steps
/-! # Correctness under the sealed layer: lists that fit give the true response

This is the twin of `Correct.Opens` for the scheme of `Sealed/Layer`. Any adversary runs the game, the coordinator of `Identify/Coordinator`
joined with cheaters among them. At the end a judge reads its output, the log and all processes, and names any list of attempts. Each
entry gives an online phase of six rounds with the data of `Correct.Phase`, and a process and a phase number at each signer. Let the processes
of the honest signers hold online runs with one first hash that have sent their six messages, let the lists of rounds 2, 5 and 6 hold
their entries and fit, let the named public outputs be those of the batch at one honest signer, and let the named public part of the nonce
have the image that the batch gives. Within the budget, for each such attempt that is taken,
the response is y plus the offset plus c s1, and the signature is valid if the attempt is short. Here s is a valid key through the stored
shares, and y is the value through the honest points of the nonce plus a public part that the judge names. The claims ask that each kept
key is reported on each path of the set-up, which is classical in the quantum claim too.

*Error.* It is that of `Correct.Opens` with the terms of `Sealed/Statement`, for all named attempts at once. Runs and keys are counted by their
caps, and `Room` charges up to 128 runs to each step. `OpensFigures` gives values. No lattice assumption enters. Pair keys are uniform here, so the
terms for ML-KEM are absent, and forged tags would break the claim.

*Limits*, beside those of `Sealed/Layer`. Each first part of the public part has a second part with the right image, so the claim does not fix
the response: its first clause says that the list of round 6 opens the shared part of the nonce plus c s1, for the challenge c that the
list of round 2 gives. That the public part is the right one and the nonce has the right size is not claimed
here. `Identify/Batch` claims the rounding for honest rounding parties, and a corrupt one may spoil each attempt. No claim here says that an attempt is taken or short, or that
a phase which the coordinator ends meets this event: `Identify/Ends` and `Identify/Signs` treat these phases apart. A phase that takes one
more input after round 6 leaves the event. One fork of all honest signers in one
session ends the claim for all keys. `Witness/FinishStatement` has a run that meets the event. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
open MoulinMajority.Sessions (Room Shares)
open MoulinMajority.Correct (Short offset fails)
variable {G : Setup} {V : Type} {D : Form G V}

/-- The numbers of a process and of its online phase at each party, and the phase as the coordinator sees it. The number of the batch in
`Correct.Phase` is not read. -/
abbrev Named (G : Setup) := (Party G → ℕ × ℕ) × Correct.Phase G
variable (v : Correct.Phase G)
/-- Process n.1 of party j is live, holds the points o and has sent the six messages of its phase n.2, which starts at the hash first. Round 6
has no reply, so the phase still waits. -/
def SentAll (q : Desk G V) (n : ℕ × ℕ) (first : Dig) (j : Party G) (o : OutputShares) : Prop := ∃ a ∈ q.procs n.1, a.live ∧ (a.phase n.2).1 = first ∧
  ∃ e ∈ a.memory.phases (n.2 + 1), e.own = o ∧ e.wait.isSome ∧ e.transcript.task = v.d.task ∧ e.transcript.past.drop 5 = v.d.past ∧
    ∃ b₁ b₂ b₃ b₄ b₅ b₆, e.log.map (·.2) = [b₆, b₅, b₄, b₃, b₂, b₁] ∧ b₂.toCoordinator = v.lw j ∧ b₅.entry j = v.lb j ∧ b₆.toCoordinator = v.lz j
/-- On the replies that process p of party j took up to the commit point, the steps of j end with the named public outputs. `Transcript.gots`
lists the replies in order, each with its list of entries, and `PartySteps.after` gives the steps that are left after them (`Model/Steps`). -/
def Passed (q : Desk G V) (p : ℕ) (j : Party G) : Prop := ∃ a ∈ q.procs p, ∃ b ∈ a.memory.batch, ∃ κ,
  (a.t.plan.party a.t j).after b.transcript.gots = .done κ ∧ κ.revealed = v.told
/-- The key is kept, the named outputs are those of one honest signer, the named public part has the right image, each honest signer has
sent its messages, and the lists fit. -/
def Finished (pub : List KeyInfo) (q : Party G → Desk G V) (n : Party G → ℕ × ℕ) (A : Mat) (o : Party G → OutputShares) : Prop :=
  (∃ S K, v.d.task = .batch S v.key K) ∧ v.key ∈ pub ∧ (∃ j ∈ v.d.task.parties \ G.corrupt, Passed v (q j) (n j).1 j) ∧
  v.image A v.τ = A.app v.pub.1 + v.pub.2 ∧ (∃ first, ∀ j ∈ v.d.task.parties \ G.corrupt, SentAll v (q j) (n j) first j (o j)) ∧
  fit G.point v.d.task.parties v.d.task.f v.lw = some v.cw ∧ fit G.point v.d.task.parties v.d.task.f v.lb = some v.cb ∧
  fit G.point v.d.task.parties v.d.task.f v.lz = some v.cz
/-- s is a valid key for the public vector, and the stored shares of the honest members lie on polynomials through it. -/
def Through (st : Party G → Shares G) (A : Mat) (key : KeyInfo) (s : Pair) : Prop := let r := (G.params key.committee).row
  InRange s ∧ Proof.Passes r s ∧ Common.image A s = key.t ∧ ∃ c, c 0 = keyAndGram r s ∧
    ∀ j ∈ G.members key.committee \ G.corrupt, (j, key, curve (G.f key.committee) c (G.point j)) ∈ st j
/-- The response is y plus the offset plus c s1, and the signature is valid if the attempt is short. -/
def TrueResponse (st : Party G → Shares G) (A : Mat) (o : Party G → OutputShares) (p : Pick) (σ : Sig) (ok : Prop) : Prop :=
  ∃ s, Through st A v.key s ∧ σ.z = (v.y o).1 + offset p.k + scale p.c (modq s.1) ∧ (Short A s (v.y o) p σ → ok)
/-- The steps of `Correct.fails` on the named phase, with the event read on the machines. The state of the ideal game is not read. -/
def misled (x : Named G) (w : Log (layered D)) (st : Party G → Shares G) (q : Party G → Desk G V) : Box.X Bool :=
  fails x.2 (fun _ A _ _ o => Finished x.2 w.pub.1 q x.1 A o ∧ Budget w) (fun _ A _ => TrueResponse x.2 st A) GameState.init
/-- A judge reads the output of the adversary, the log and the processes, and names attempts. -/
abbrev Namer (D : Form G V) (α : Type) := α → Log (layered D) → (Party G → Desk G V) → List (Named G)
/-- The chance that a named attempt of a finished phase gives a false response or a refused signature, within the budget. -/
def misleads {α : Type} (J : Namer D α) (A : Threshold.Adversary (layered D) α) : ℝ := (model D).adv (.random (Oracle.law G)) G.corrupt
  (fun a g => let q (i : Party G) := (g.state i).2
    (true ∈ ·) <$> ((J a g.log q).mapM fun x => misled x g.log (fun i => (g.state i).1.1) q).via fun z => .ask (.inl z) .ret) A
/-- The bound for gains v. -/
def Opens : Prop := ∀ (G : Setup) (V α : Type) (D : Form G V) (J : Namer D α) (A : Threshold.Adversary (layered D) α) n₀ M₀ S₀ M (v : Gains), G.Ok →
  Room D.driver n₀ M₀ S₀ M → Reported D → Grows v → v.Bounds Threshold.Move.isOracle A → Common.Sends Threshold.Move.isOracle A M → let c := n₀ + own G M
  Near (misleads J A) (blameError G) (rootTerm v G c M) (addedTerm v G c M)
/-- The bound for a classical adversary with q calls. -/
def OpensClassical : Prop := ∀ (G : Setup) (V α : Type) (D : Form G V) (J : Namer D α) (A : Threshold.Adversary (layered D) α) n₀ M₀ S₀ M q, G.Ok →
  Room D.driver n₀ M₀ S₀ M → Reported D → (∀ i, Law.Calls Threshold.Move.isOracle (A i) q) → Common.Sends Threshold.Move.isOracle A M →
  misleads J A ≤ blameError G + addedTerm (.counted q) G (n₀ + own G M) M
/-- The bound for q calls in superposition, in d layers, and h classical calls. -/
def OpensQuantum : Prop := ∀ (G : Setup) (V α : Type) (D : Form G V) (J : Namer D α)
  (A : Quantum.Attacker _ (Threshold.Move (layered D)) Threshold.Move.Reply α) n₀ M₀ S₀ M q d h, G.Ok → Room D.driver n₀ M₀ S₀ M → Reported D →
  A.Caps Threshold.Move.isOracle 1 q d h → Common.Sends Threshold.Move.isOracle A.shadow M → let v := Gains.quantum q d h; let c := n₀ + own G M
  Near (misleads J A.shadow) (blameError G) (rootTerm v G c M) (addedTerm v G c M)
/-- Values at 128 machines, 2^56 steps, 2^64 runs and a set-up with 2^40 calls. The classical bound at 2^128 calls with one key and with 2^23
keys, at 2^192 calls and at 2^257 calls, and the share of the layer at 2^128 calls. The quantum term for collisions is cubic in calls of
full depth and in classical calls. The whole quantum bound with one key, at 2^128 calls in 2^64 layers beside 2^64 classical calls, and at
full depth with no classical call. -/
def OpensFigures : Prop := ∀ G : Setup, G.n = 128 → G.maxRuns = 2 ^ 64 →
  let e (q : ℕ) := addedTerm (.counted q) G (2 ^ 40 + own G (2 ^ 56)) (2 ^ 56); let b (q : ℕ) := blameError G + e q
  let k (q d h : ℕ) := (Gains.quantum q d h).collide 1 (2 ^ 40 + own G (2 ^ 56)) (1 / 2 ^ 512)
  (G.maxKeys = 1 → b (2 ^ 128) ≤ 1.001 / 2 ^ 146 ∧ 1 / 2 ^ 129 ≤ b (2 ^ 192) ∧ b (2 ^ 192) ≤ 1 / 2 ^ 128) ∧ (G.maxKeys = 2 ^ 23 → b (2 ^ 128) ≤ 1.001 / 2 ^ 123) ∧
  1 ≤ e (2 ^ 257) ∧ 1 / 2 ^ 193 ≤ e (2 ^ 128) ∧ e (2 ^ 128) ≤ 1 / 2 ^ 192 ∧
  1 / 2 ^ 125 ≤ k (2 ^ 128) (2 ^ 128) 0 ∧ 1 ≤ k (2 ^ 170) (2 ^ 170) 0 ∧ 1 ≤ k 0 0 (2 ^ 170) ∧
  (G.maxKeys = 1 → ∀ l : ℝ, 0 ≤ l → let c := 2 ^ 40 + own G (2 ^ 56)
    let under (v : Gains) := Near l (blameError G) (rootTerm v G c (2 ^ 56)) (addedTerm v G c (2 ^ 56))
    (under (.quantum (2 ^ 128) (2 ^ 64) (2 ^ 64)) → l ≤ 1.001 / 2 ^ 146) ∧ (under (.quantum (2 ^ 128) (2 ^ 128) 0) → l ≤ 1 / 2 ^ 123))
end MoulinMajority.Sealed.Identify
