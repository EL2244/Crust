import Common.Threshold.Course
import MoulinHelped.Threshold.Phase
import MoulinHelped.Threshold.Relay
import MoulinHelped.Witness.Spec.NonzeroKeyFast
/-! # Courses of the common game that end in a signature

The scheme is that of Threshold/Relay, with the honest coordinator. In some course the parties make a key, run a batch and approve a
request. The honest parties send the messages of an online phase, in six rounds or in the four rounds of a short session. The network
fits the lists or adds the messages, and hands the coordinator the rounded commitment and the response that the steps of Model/Correct
compute from them and from the public part of the batch. In the last event of the course the coordinator notes a valid signature.

Limits. The witnesses choose the oracles and the draws, so the claims bound no chance from below, beyond 0, and they are no claim of
Model.Reaches. That claim is in Live/Reach, under one unproved premise. Each course has three parties and a plain batch. In
six rounds all three sign and are honest, so no party helps. In the short session two sign and one helps. These two runs have the table, the
key, the nonce and the limits of Witness/Spec/NonzeroKey and NonzeroKeyFast: the matrix is 511 * 2^13 times the identity on five rows, each
half of the key has one coefficient 1, the nonce is short, and the hash is constant but for three points.

In the third course one of the two signers of a short session is corrupt, and follows the protocol in the deal, the rounding, the deposit
and the online phase (Threshold/Phase). This run is degenerate. The matrix, the key, the nonce modulo q, its public part and the opened
response are 0, the hash is constant and the message is empty. So the signature is the one that the coordinator forms from the input 0, with
no signer, and the claim shows only that the premises on a finished phase can be met. The challenge is 0, which FIPS 204 never gives: the
table lies in the rare event of Model/ShortChallenge. -/
noncomputable section
namespace MoulinHelped.Threshold
open Finset Shared.Games Moulin.Proof Common Common.Threshold
variable {G : Setup}

/-- The message b has left the run a after its commit point: it stands in the log of the run, or it is the deposit of a helper whose
batch is ready. -/
def Left (a : OnlineRun G) (b : Message G) : Prop := (∃ y ∈ a.log, y.2 = b) ∨
  (∃ p, a.result = some (some p)) ∧ a.party ∉ a.transcript.task.signers ∧ b = { sum := a.own.2 .part }
/-- Each such message is an output of its party in the log of the common game, where the network reads it. -/
def Said (w : Log (scheme G)) (z : GameState G) : Prop :=
  ∀ a ∈ z.2.runs, ∀ b, Left a b → ∃ n x key l, .step a.party n x (.sent b, key) l ∈ w.events
/-- The same for the messages before a commit point. -/
def SaidEarly (w : Log (scheme G)) (z : GameState G) : Prop :=
  ∀ a ∈ z.1.runs, ∀ y ∈ a.log, ∃ n x key l, .step a.party n x (.sent y.2, key) l ∈ w.events
/-- In each course the messages that the resource holds as sent are outputs in the log. -/
def Logged : Prop := ∀ (G : Setup) o c, G.Ok → (coordinated G).Course o G.corrupt c → SaidEarly c.log.strip c.shared ∧ Said c.log.strip c.shared
/-- The request of an online phase: its key, signers, message, batch, attempts and kind. -/
def requestOf (v : Correct.Phase G) (sid : SessionId G) : Request (types G) :=
  ⟨holding G v.key, v.d.task.signers, v.msg, .attempts sid v.attempts (v.d.past.head?.any (·.fast))⟩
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
/-- A course with a short session, honest parties, a helper and the true public part. The signature passes the same test. Verify also
refuses the response that the signers' last messages form alone, and the one that the coordinator's own term forms alone. -/
def SignsShort : Prop := ∃ (G : Setup) (o : _) (b : Correct.FastPhase G), G.Ok ∧ G.corrupt = ∅ ∧ b.d.task.signers ≠ b.d.task.parties ∧
  Ends o b.phase b.Completed fun z A a s q σ => TruePart b.phase z a ∧ b.phase.Tested o z A a s q σ True ∧
    let m := ∑ j ∈ b.d.task.signers, b.m₄ j
    ∀ n, σ.z = b.formed q n (m + b.h₄) → ∀ x ∈ [m, b.h₄], Correct.Refused o (b.key.pk A) b.phase.msg σ.ct (b.formed q n x)
/-- A course with a short session, an honest helper and the true public part, in which the signers hold as many corrupt parties as the
committee bears, and at least one. -/
def SignsShortBeside : Prop := ∃ (G : Setup) (o : _) (b : Correct.FastPhase G), G.Ok ∧
  (0 < G.f b.key.committee ∧ #(b.d.task.signers ∩ G.corrupt) = G.f b.key.committee) ∧
  ((b.d.task.parties \ b.d.task.signers) \ G.corrupt).Nonempty ∧ Ends o b.phase (Finished b) fun z _ a _ _ _ => TruePartBeside b.phase z a
end MoulinHelped.Threshold
