import MoulinHelped.Witness.PackedCoordinator.Spec
import MoulinHelped.Witness.Spec.FullChallenge
/-! # An online phase beside the honest coordinator -/
noncomputable section
namespace MoulinHelped.Witness.Beside
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Packed.CoordinatorWitness

/-- The corrupt side opens no online phase, of six rounds or of four. -/
def NoOpens {G : Setup} (B : Cheaters G) : Prop := ∀ x s, Law.Calls (fun y : Move G => y matches .online (.sign ..) | .online (.fastSign ..)) (B.act x s) 0
/-- Beside a corrupt side that starts no batch and opens no phase, the coordinator leads a batch and an online phase to a
valid signature whose challenge has 49 coefficients other than 0, on the true public part, and no finding names a
party, pairs two or holds a misfit. A finding may list silent parties. The witness chooses the table and the draws. There the matrix and the key are 0, H
is constant, the three parties are honest, and a second batch is refused at its start, since the setup allows one
batch. -/
def Phase : Prop := ∃ (G : Setup) (B : Cheaters G) (n : ℕ) (g : Oracles) (y : RunSummary G) (z : GameState G) (v : Correct.Phase G), G.Ok ∧ NoStarts B ∧
  NoOpens B ∧ Walks B n g y z ∧ (∀ x ∈ y.2.2.1, x.2.blamed = [] ∧ x.2.disputes = [] ∧ x.2.misfit = none) ∧ v.key = y.1 ∧
  fixed g (Correct.fails v v.Completed (fun z _ a o p _ ok => ¬ (ok ∧ #{k | p.c k ≠ 0} = 49 ∧ v.TruePublic z a o)) z) = .pure true
/-- Beside a corrupt side that starts no batch and opens no phase, one set fails. Its finding names one party, which is
corrupt, and nothing else. The failure comes in an online phase: each honest party of the set has opened a phase on a
batch of the key. In the witness the corrupt party follows its steps through key generation and the batch, and answers
the opening with a word of the wrong kind. -/
def Blames : Prop := ∃ (G : Setup) (B : Cheaters G) (n : ℕ) (g : Oracles) (y : RunSummary G) (z : GameState G) (S : List (Party G)) (x : Finding G), G.Ok ∧
  NoStarts B ∧ NoOpens B ∧ Walks B n g y z ∧ y.2.2.1 = [(S, x)] ∧ (∃ i ∈ S, i ∈ G.corrupt ∧ x.blamed = [i] ∧ y.2.1.blamed = [i]) ∧ x.disputes = [] ∧
  x.silent = [] ∧ x.misfit = none ∧ ∀ j ∈ S, j ∉ G.corrupt →
    ∃ a ∈ z.2.runs, a.party = j ∧ (∃ K, a.transcript.task = .batch S.toFinset y.1 K) ∧ ∃ r ∈ a.transcript.past.head?, r.request.1 ≠ []
end MoulinHelped.Witness.Beside
