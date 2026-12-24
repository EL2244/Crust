import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Signer.Engine.LinkWitWalk
import MoulinHelped.Model.Coordinator
import MoulinHelped.Model.Steps
/-! # Witnesses beside the coordinator for a packed batch

At 7 of 9 with two slots, cheaters lead to a blamed helper, to a dispute pair, and to a helper blamed by the replay
after the check refuses its false opening. With no cheating the signers reach a ready batch. The witnesses choose
oracles and draws. -/
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness
open Classical Finset MoulinHelped Moulin.Proof Common
open Moulin.Proof.Box (Ora)
open Moulin.Base.Four.Wit.Walk (Walk)
variable {G : Setup}

/-- One committee of nine parties with threshold 7, whose corrupt parties are among the parties 7 and 8. -/
def Nine (G : Setup) : Prop := G.Ok ∧ G.n = 9 ∧ G.members 0 = univ ∧ G.threshold 0 = 7 ∧ G.f 0 = 3 ∧ ∀ i ∈ G.corrupt, 7 ≤ i.val
/-- Party j is a signer of the failed set S of nine parties: one of its seven least. -/
def Keeps (S : List (Party G)) (j : Party G) : Prop := S.length = 9 ∧ j ∈ S.take 7
/-- Party i is a helper of that set: a member outside its seven least. -/
def Helps (S : List (Party G)) (i : Party G) : Prop := S.length = 9 ∧ i ∈ S ∧ i ∉ S.take 7
/-- The cheaters never complain. -/
def Mild (B : Cheaters G) : Prop :=
  ∀ x s, Law.Spends (fun _ => false) (B.act x s) 0 fun y _ => ∀ i j, y.1.said i ≠ .complaint j
/-- The cheaters start no batch. -/
def NoStarts (B : Cheaters G) : Prop :=
  ∀ x s, Law.Calls (fun y : Move G => y matches .start _ (.batch ..)) (B.act x s) 0
/-- At the table g, the coordinator beside the cheaters B can reach the account y and the state z in n batches, where an
honest party has reported the key. -/
def Walks (B : Cheaters G) (n : ℕ) (g : Oracles) (y : RunSummary G) (z : GameState G) : Prop := (∀ x, g x ∈ (Ora.law x).support) ∧
  Walk g (((B.withCoordinator n) ()).serve (host (mode realHooks fun _ _ _ => pure 0)) GameState.init) (y, z) ∧ ∃ j, (j, y.1) ∈ z.2.reports
/-- The packed batch on all parties of the key's committee, with K attempts, 2 slots and 7 signers. -/
def pack (key : KeyInfo) (K : ℕ) : Task G := .batch univ key ⟨K, 2, 7, ((univ : Finset (Party G)).filter fun j => j.val < 7).image G.point⟩

/-- A finding on the first failed set can name a corrupt helper. -/
def Named : Prop := ∃ (G : Setup) (B : Cheaters G) (n : ℕ), Nine G ∧
  0 < odds B n fun y => ∃ x ∈ y.2.2.1.head?, ∃ i ∈ x.2.blamed, i ∈ G.corrupt ∧ Helps x.1 i
/-- With cheaters that never complain, a finding can pair an honest signer with a corrupt helper. -/
def Paired : Prop := ∃ (G : Setup) (B : Cheaters G) (n : ℕ), Nine G ∧ Mild B ∧
  0 < odds B n fun y => ∃ x ∈ y.2.2.1.head?, ∃ j i, {j, i} ∈ x.2.disputes ∧ j ∉ G.corrupt ∧ Keeps x.1 j ∧ i ∈ G.corrupt ∧ Helps x.1 i
/-- With cheaters that never complain and start no batch, a finding can name corrupt helpers alone, after each honest
signer has sent 17 messages and ended. -/
def Replayed : Prop := ∃ (G : Setup) (B : Cheaters G) (n : ℕ) (g : Oracles) (y : RunSummary G) (z : GameState G), Nine G ∧ Mild B ∧
  NoStarts B ∧ Walks B n g y z ∧ ∃ x ∈ y.2.2.1.head?, x.2.blamed ≠ [] ∧ x.2.disputes = [] ∧ x.2.silent = [] ∧
    x.2.misfit = none ∧ (∀ i ∈ x.2.blamed, i ∈ G.corrupt ∧ Helps x.1 i) ∧ ∃ K, ∀ j, Keeps x.1 j → j ∉ G.corrupt →
      ∃ a ∈ z.1.runs, a.party = j ∧ a.transcript.task = pack y.1 K ∧ a.log.length = 17 ∧ a.wait = none
/-- With cheaters that start no batch, no set fails, and each honest signer holds a batch that is ready to sign. -/
def Loads : Prop := ∃ (G : Setup) (B : Cheaters G) (n : ℕ) (g : Oracles) (y : RunSummary G) (z : GameState G) (K : ℕ), Nine G ∧
  NoStarts B ∧ Walks B n g y z ∧ y.2.2.1 = [] ∧ ∀ j ∈ (pack y.1 K : Task G).holders \ G.corrupt,
    ∃ a ∈ z.2.runs, a.party = j ∧ a.transcript.task = (pack y.1 K : Task G).afterCommit ∧ (∃ p, a.result = some (some p)) ∧
      ∃ b ∈ z.1.runs, b.party = j ∧ b.transcript.task = pack y.1 K ∧ b.result.isSome ∧ b.transcript.afterCommit.past <:+ a.transcript.past

/-- All witnesses beside the coordinator for a packed batch. -/
def All : Prop := Named ∧ Paired ∧ Replayed ∧ Loads
end MoulinHelped.Packed.CoordinatorWitness
