import MoulinHelped.Fallback.Witness.Statement
/-! # A witness for a false value that six rounds find

One run of the game beside the coordinator of Fallback/Coordinator, at a chosen table of the oracles and chosen draws. Its chance is
above 0, and no larger bound is claimed. The codeword test compares all places, and the claim does not name the false one. No clause says that the cheater causes the misses of the four-round phase. In the proof's run the cheaters
set its four sums by pads that they compute from the honest signers' shares, which a real cheater does not know. The first sum
is 0 and is not shown true, so the run may lie in the rare event that a false commitment passes the check. All signs of the
batch are -1 there, and no clause says that an attempt would pass the hidden test. FIPS 204 never gives the challenge 0. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback.Witness
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup}

/-- Each answer that the program p can give meets P. -/
def Answers (P : CorruptReply G → Prop) {σ : Type} : Prog (Move G) Move.Reply (CorruptReply G × σ) → Prop
  | .ret a => P a.1 | .draw _ k => ∀ b, Answers P (k b) | .ask _ k => ∀ r, Answers P (k r)
/-- No party misses a deadline, and each corrupt party answers each round with a message. After the commit point the coordinator's
steps then blame a corrupt party by the codeword test alone. -/
def SendsMessages (B : Cheaters G) : Prop := ∀ x s, Answers (fun a => a.mute = ∅ ∧ ∀ j ∈ G.corrupt, ∃ b, a.said j = .sent b) (B.act x s)
/-- Each honest party of S has opened a phase of the given kind on the attempts ts of the batch that is ready at D, and has sent n
messages in it. -/
def OpenedOn (z : GameState G) (D : Transcript G) (S : List (Party G)) (ts : List ℕ) (four : Bool) (n : ℕ) : Prop := ∀ j ∈ S, j ∉ G.corrupt →
  ∃ a ∈ z.2.runs, a.party = j ∧ a.log.length = n ∧ a.transcript.task = D.task ∧ a.transcript.past.drop n = D.past ∧
    ∃ r ∈ a.transcript.past[n - 1]?, r.request.1 = ts ∧ r.fast = four
/-- The whole committee takes part in a batch with no helper. Under the limit 2, a four-round phase on two attempts ends with no
finding and no valid signature, and the rule gives six rounds for the next attempt, on the same batch.
Each honest party sends three messages in that phase, which then ends with a finding that names one corrupt party and nothing else.
In the proof's run four parties sign and one is corrupt. Its messages in rounds 1 and 2 fit those of the honest parties, and it sends
a false symbol of the commitment, at its first place mod q, in round 3. The matrix and the key are 0, and H is constant with challenge 0. -/
def LieFound : Prop := ∃ (G : Setup) (B : Cheaters G) (n : ℕ) (g : Correct.Tables) (y : RunSummary G × Memory G) (z : GameState G) (S : List (Party G)) (i : Party G)
  (D : Transcript G), G.Ok ∧ Passive B ∧ SendsMessages B ∧ Walks B n 2 g y z ∧ S.toFinset = G.members y.1.1.committee ∧ (∃ j ∈ S, j ∉ G.corrupt) ∧ i ∈ S ∧ i ∈ G.corrupt ∧
  y.1.2.2.1 = [(S, { blamed := [i] })] ∧ y.1.2.1.blamed = [i] ∧
  y.2.log = [⟨[], false, true, true, 0, 1, 0⟩, ⟨[], true, true, false, 0, 2, 0⟩] ∧
  (∃ K, D.task = .batch S.toFinset y.1.1 K) ∧ OpenedOn z D S [0, 1] true 4 ∧ OpenedOn z D S [2] false 3
end MoulinHelped.Fallback.Witness
