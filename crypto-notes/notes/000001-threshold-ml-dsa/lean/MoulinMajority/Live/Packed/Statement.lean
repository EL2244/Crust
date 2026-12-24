import MoulinMajority.Live.Reach
/-! # A packed batch passes its check and its commit point

The network of Live/Network makes a key, and its coordinator then runs one batch with no party named as late, packed as the rule of selection allows.
Corrupt parties take the protocol's steps, as dealers, helpers and signers, but add no wide mask in key generation. The claim bounds the chance that some honest signer does not end
with a ready batch under the key. At 17 of 25 the batch has five slots and runs on all 25 parties. Channels are ideal, the oracles are random and
all draws are the game's own.

Limits. No session is run, so no signature is shown on a packed batch, and the chance that its attempts are void is not bounded here. -/
noncomputable section
namespace MoulinMajority.Live.Packed
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup}

/-- The batch that the rule of selection picks first, with K attempts. -/
def first (key : KeyInfo) (K : ℕ) : Task G := let all := (G.members key.committee).sort (· ≤ ·)
  let y := ({ allowed := all } : Selector G).widen key.committee (all.take (G.threshold key.committee))
  .batch y.1.toFinset key ⟨K, y.2.1, y.2.2⟩
/-- The task t is the one batch that was started, each honest party ran it, and each honest signer holds a ready batch under the key. -/
def Ready (t : Task G) (key : KeyInfo) (z : GameState G) : Prop :=
  z.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = 1) ≤ 1 ∧
  (∀ j ∈ t.parties \ G.corrupt, ∃ a ∈ z.1.runs, a.party = j ∧ a.transcript.task = t) ∧
  ∀ j ∈ t.signers \ G.corrupt, ∃ a ∈ z.2.runs, a.party = j ∧ a.transcript.task = t.afterCommit ∧ ∃ p, a.result = some (some p) ∧ p.key = key
/-- The driver names no party as late and asks for no session. -/
def driver (c runs K : ℕ) (search : Search G) : Driver G := ⟨c, runs, K, search, fun _ => none, false, ∅⟩
/-- The chance that the batch is not ready. -/
def fails (G : Setup) (D : Driver G) : ℝ := (Correct.watched fun (o : Output G) z =>
  pure (decide ¬ (o.1.1.committee = D.committee ∧ Ready (first o.1.1 D.size) o.1.1 z))).chance (network D 1)

/-- **The batch is ready**, but for failed key generation, a chance end and the errors of the check and of key consistency. -/
def Loads : Prop := ∀ (G : Setup) c K (search : Search G), G.Ok → Room G c 2048 1 → (G.members c).Nonempty →
  fails G (driver c 2048 K search) ≤ 2 / 2 ^ (22.88 : ℝ) + (2 + samplerFactor G) / 2 ^ 90 + 4 * checkError G + G.maxKeys / 2 ^ 146
/-- **At 17 of 25 with 8 corrupt**, within the caps of the bounds on forgery, a batch of 32 attempts in five slots on all 25 parties is ready but for 2^-21. -/
def AtCaps : Prop := ∃ G : Setup, G.Ok ∧ Clean.Sizes G G.maxRuns ∧ G.n = 25 ∧ #(G.members 0) = 25 ∧ G.threshold 0 = 17 ∧ #(G.members 0 ∩ G.corrupt) = 8 ∧
  (∀ key : KeyInfo, key.committee = 0 → first key 32 = (.batch (G.members 0) key ⟨32, 5, 17⟩ : Task G)) ∧
  ∀ search, (driver 0 2048 32 search : Driver G).size = 32 ∧ fails G (driver 0 2048 32 search) ≤ 1 / 2 ^ 21
end MoulinMajority.Live.Packed
