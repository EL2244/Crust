import MoulinMajority.Live.Hints.Statement
import MoulinMajority.Live.Packed.Statement
/-! # An honest network reaches a signature on packed batches

The network is that of Live/Hints with no party named as late, so the rule of selection packs its batches: at 17 of 25 in five slots on all 25 parties.
Corrupt parties take the protocol's steps in key generation, but for the wide mask, and in each batch and session that they join. The claims bound the
chance that no valid signature on the message comes out of a session that continues a packed batch.

One step is new. In a packed batch the nonce less its mask is not among the revealed outputs. The coordinator reads it in round 6, and `unpack` adds its
rounding to the sum of the rounding messages, as `RoundLog.word` does. The coordinator then forms the signatures as in Live/Signatures.

Limits. The least 2 f + 1 members, who round, are honest. So at most N - 2 f - 1 members are corrupt, f of them need N ≥ 3 f + 1, and they lie among the helpers,
but for one signer where T = 2 f + 2. The count of batches comes from the loose chance of Live/Hints (2^-16 an attempt, one attempt of each batch), so it is no rate
and no cost. A batch with void attempts alone loses the run, and the term n/2^31 counts four attempts of each batch, so the bound is above 2^-9 from n = 2^22 and
void from 2^31. The message is fixed in advance, the network runs all n batches and calls each ended session signed, and the goal shows of a session the first message
of each honest signer. The row is the small one, channels are ideal and the oracles are random. -/
noncomputable section
namespace MoulinMajority.Live.PackedSign
open Classical Finset Shared.Games Moulin.Proof Common Common.Threshold MoulinMajority.Threshold
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

/-- What the coordinator read in round 6 for place g of attempt τ: the nonce less its mask. -/
def shown (t : Task G) (h : RoundLog G) (τ g : ℕ) : Moulin.Fp := let c := Packed.polysPerUnit t
  h.read t 6 (h.rounds[5]?.elim (fun _ => {}) (·.1)) (c * (11 * τ + g / 256) + g % 256 % c) (g % 256 / c)
/-- The rounding of these values, at the places of each attempt's rounding candidate. -/
def extra (b : BatchRecord G) (n : ℕ) : Fq := ∑ τ ∈ range b.task.attempts with Correct.roundingPair b.transcript τ = n / 2816,
  let r := rounded b.task (shown b.task b.rounds τ) 0; flat (modq r.1, modq r.2) (n % 2816)
/-- The record with this rounding added to the message of the least rounding party. -/
def unpack (w : SessionRecord G) : SessionRecord G := let b := w.batch
  { w with batch := { b with rounds := { b.rounds with rounds := b.rounds.rounds.modify 2 fun y => (fun i =>
    if b.task.rounders.min = (i : WithTop (Party G)) then { y.1 i with toCoordinator := (y.1 i).toCoordinator + ofQ (extra b) } else y.1 i, y.2) } } }
/-- The network of Live/Network, whose coordinator unpacks its records before it forms the signatures. -/
def network (D : Driver G) (n : ℕ) : Adversary G (Output G) := fun u => do
  let (tale, ws) ← (faithful D (n + 1)).lift.withFirstBatches n u
  let outs ← (ws.map unpack).mapM fun w => w.outcomes.via fun z => call (Move.online (.ora z))
  pure (tale, ws.map unpack, outs.flatten)
/-- It then names its first valid outcome, as the signer of Live/Reach. -/
def signer (D : Driver G) (n : ℕ) (o₀ : Threshold.Opened G) : Adversary G (Threshold.Opened G) := fun u => do
  let y ← network D n u
  let some o := y.2.2.find? (·.valid) | pure o₀
  (fun x => (o.opened x).getD o₀) <$> o.values.via fun z => call (Move.online (.ora z))

/-- The rule of selection packs, and the members who round are honest. -/
structure Packs (G : Setup) (c : ℕ) : Prop where
  room : 3 ≤ G.f c ∧ 2 * G.f c + 3 ≤ #(G.members c)
  honestFirst : ∀ j ∈ ((G.members c).sort (· ≤ ·)).take (2 * G.f c + 1), j ∉ G.corrupt
/-- The phase o is on the message m under a key of committee c, and it continues a packed batch, as the rule picks it with no finding, that an honest party passed. -/
def Continues (c : ℕ) (m : Bytes) (o : Threshold.Opened G) (w : World G) : Prop := o.msg = m ∧ o.key.committee = c ∧
  ∃ a ∈ w.runs, a.result.isSome ∧ a.transcript.task.slots ≠ 0 ∧ (∃ K, a.transcript.task = Packed.first o.key K) ∧
    o.transcript.task = a.transcript.afterCommit.task ∧ a.transcript.afterCommit.past <:+ o.transcript.past
/-- The goal of Threshold/Relay, on such a phase. -/
def opensPacked (c : ℕ) (m : Bytes) (o : Threshold.Opened G) (z : GameState G) : X Bool := (· && decide (Continues c m o z.1)) <$> opens o z.2
/-- The bound of Live/Hints, with n/2^31 for batches whose attempts are all void. -/
def failure (G : Setup) (n k : ℕ) (ρ ε : ℝ) : ℝ := Hints.failure G n k ρ ε + n / 2 ^ 31

/-- **In the scheme's own game**, for each bound ρ on the failure of an attempt. -/
def OpensWith : Prop := ∀ (G : Setup) c attempts (search : Search G) m n k (ρ ε : ℝ) o₀, G.Ok → Room G c 256 n → Packs G c → 0 < ρ → 0 ≤ ε →
  FailsFit (.ofReal ρ) (.ofReal ε) →
  1 - failure G n k ρ ε ≤ (Correct.watched (opensPacked c m)).chance (signer (oneSession c 256 attempts search m ∅) n o₀)
/-- **With no computed premise.** -/
def Opens : Prop := ∀ (G : Setup) c attempts (search : Search G) m n k o₀, G.Ok → Room G c 256 n → Packs G c →
  1 - failure G n k (1 - 1 / 2 ^ 16) (1.001 / 2 ^ 20) ≤ (Correct.watched (opensPacked c m)).chance (signer (oneSession c 256 attempts search m ∅) n o₀)
/-- **In the common game**, whose goal names neither the batch nor the message nor the committee. -/
def Reaches : Prop := ∀ (G : Setup) c attempts (search : Search G) m n k o₀ i, G.Ok → Room G c 256 n → Packs G c →
  (coordinated G).Reaches (.random Ora.law) G.corrupt (Threshold.relay i (signer (oneSession c 256 attempts search m ∅) n o₀)) (failure G n k (1 - 1 / 2 ^ 16) (1.001 / 2 ^ 20))
/-- **At 17 of 25 with 8 corrupt helpers**, within the caps of the bounds on forgery: the batch that the rule picks with no finding has five slots on all 25 parties.
But for 2^-9, 2^20 batches give a signature on such a batch in the scheme's own game, and a signature in the common game. -/
def AtCaps : Prop := ∃ G : Setup, G.Ok ∧ Clean.Sizes G G.maxRuns ∧ #(G.members 0) = 25 ∧ G.threshold 0 = 17 ∧ #(G.members 0 ∩ G.corrupt) = 8 ∧ Packs G 0 ∧
  (∀ (key : KeyInfo) K, key.committee = 0 → Packed.first key K = (.batch (G.members 0) key ⟨K, 5, 17⟩ : Task G)) ∧
  ∀ attempts search m o₀, let A := signer (oneSession 0 256 attempts search m ∅) (2 ^ 20) o₀
    1 - (1 / 2 ^ 9 : ℝ) ≤ (Correct.watched (opensPacked 0 m)).chance A ∧
      ∀ i, (coordinated G).Reaches (.random Ora.law) G.corrupt (Threshold.relay i A) (1 / 2 ^ 9)
end MoulinMajority.Live.PackedSign
