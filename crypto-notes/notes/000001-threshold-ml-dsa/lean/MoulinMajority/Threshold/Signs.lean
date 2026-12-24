import Common.Threshold.Course
import MoulinMajority.Threshold.Relay
import MoulinMajority.Witness.Spec.NonzeroKey
/-! # A course of the common game that ends in a signature

The scheme is that of Threshold/Relay, with the honest coordinator. In some course the parties make a key, run a batch and approve a
request. Each signer sends the six messages of the online phase. The network fits the lists, and hands the coordinator the rounded
commitment and the response that the steps of Model/Correct compute from these messages and from the public part of the batch. In the
last event of the course the coordinator notes a valid signature.

Limits. The witness chooses the oracles and the draws, so the claim bounds no chance from below, beyond 0, and it is no claim of
Model.Reaches. That claim is in Live/Reach, with honest signers and under one unproved premise. The three parties are honest and the batch is plain. The matrix is
511 * 2^13 times the identity on five rows, each half of the key has one coefficient 1, the nonce is short, and the hash is constant but for
three points, so anyone can sign at this table. Each party holds s1 and the parties' part of the nonce whole, so the weights are not tested. -/
noncomputable section
namespace MoulinMajority.Threshold
open Finset Shared.Games Moulin.Proof Common Common.Threshold
variable {G : Setup}

/-- Each message that the resource holds as sent after a commit point is an output of its party in the log, where the network reads it. -/
def Said (w : Log (scheme G)) (z : GameState G) : Prop :=
  ∀ a ∈ z.2.runs, ∀ y ∈ a.log, ∃ n x key l, .step a.party n x (.sent y.2, key) l ∈ w.events
/-- The same for the messages before a commit point. -/
def SaidEarly (w : Log (scheme G)) (z : GameState G) : Prop :=
  ∀ a ∈ z.1.runs, ∀ y ∈ a.log, ∃ n x key l, .step a.party n x (.sent y.2, key) l ∈ w.events
/-- In each course the messages that the resource holds as sent are outputs in the log. -/
def Logged : Prop := ∀ (G : Setup) o c, G.Ok → (coordinated G).Course o G.corrupt c → SaidEarly c.log.strip c.shared ∧ Said c.log.strip c.shared
/-- The request of an online phase: its key, signers, message, batch and attempts. -/
def requestOf (v : Correct.Phase G) (sid : SessionId G) : Request (types G) :=
  ⟨holding G v.key, v.d.task.parties, v.msg, .attempts sid v.attempts⟩
/-- The steps of Model/Correct find the phase v complete in the sense of held, take its attempt and form a valid signature, and good holds. -/
abbrev gives (v : Correct.Phase G) (held : GameState G → Mat → (ℕ → Option Pick) → PrepRun G → (Party G → OutputShares) → Prop)
    (good : GameState G → Mat → PrepRun G → (Party G → OutputShares) → Pick → Sig → Prop) (z : GameState G) : Box.X Bool :=
  Correct.fails v held (fun z A a s q σ ok => ¬ (ok ∧ good z A a s q σ)) z
/-- Some course ends where a live session has noted a valid signature. The phase v of its request gives this signature. The last event
of the course is the coordinator's step on the rounded commitment of the phase and on its response less the offset. -/
def Ends (o : (z : Box.Ora) → z.Ans) (v : Correct.Phase G)
    (held : GameState G → Mat → (ℕ → Option Pick) → PrepRun G → (Party G → OutputShares) → Prop)
    (good : GameState G → Mat → PrepRun G → (Party G → OutputShares) → Pick → Sig → Prop) : Prop :=
  ∃ (c : Config (forming G).scheme) (p : Session (types G)) (sid : SessionId G), (coordinated G).Course o G.corrupt c ∧ v.d.sid = some sid ∧
    fixed o ((coordinated G).delivered (p, requestOf v sid) c) = .pure True ∧ fixed o (gives v held (fun z A a s q σ => good z A a s q σ ∧
      ∃ wt ∈ v.digits A v.τ, c.log.EndsIn p (wt, σ.z - Correct.offset q.k) σ) c.shared) = .pure true
/-- With honest parties, the true public part of the nonce in a plain batch a: the sum of what the rounding parties sent in round 3, plus
the rounding of the values that the batch opened. -/
def TruePart (v : Correct.Phase G) (z : GameState G) (a : PrepRun G) : Prop := let r := rounded v.d.task ((v.told v.τ).getD 0) 0
  a.transcript.task.slots = 0 ∧ v.pub = both (Correct.roundedSum z.1 a.transcript v.τ) + (modq r.1, modq r.2)
/-- A course in six rounds, with honest parties and the true public part. The signature passes the test of Witness/Spec/NonzeroKey: under a
key other than 0, Verify refuses it on each other message and without any one or more of the four terms of the response. -/
def Signs : Prop := ∃ (G : Setup) (o : _) (v : Correct.Phase G), G.Ok ∧ G.corrupt = ∅ ∧
  Ends o v v.Completed fun z A a s q σ => TruePart v z a ∧ v.Tested o z A a s q σ True
end MoulinMajority.Threshold
