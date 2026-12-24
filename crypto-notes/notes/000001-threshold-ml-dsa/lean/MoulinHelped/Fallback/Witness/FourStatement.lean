import MoulinHelped.Fallback.Calm
import MoulinHelped.Fallback.Witness.Statement
/-! # Witnesses for a signature in four rounds

In the proofs' runs the matrix, the key, the nonce, the MAC keys and the pads are 0, and H is constant with challenge 0, which FIPS 204
never gives. So each short response verifies under each key and on each message, and each check of a signer passes on any returned
value. -/
noncomputable section
namespace MoulinHelped.Fallback.Witness
open Classical Finset Shared.Games Moulin.Proof Common Correct

/-- On a batch with no helper, a four-round phase on one attempt runs to its end with no finding, and the coordinator counts one
valid signature. The witness has the parties and the table of LimitGivesSix. The corrupt party names no pad and sends 0 in each
round, also in round 2, so the returned test value is not shown to be the true one. -/
def SignsInFour : Prop := ∃ (G : Setup) (B : Cheaters G) (n : ℕ) (g : Tables) (y : RunSummary G × Memory G) (z : GameState G) (S : List (Party G))
  (v : ℕ → Phase G), G.Ok ∧ Passive B ∧ Walks B n 2 g y z ∧
  y.2.log = [{ msg := [], four := true, linked := true, finding := false, helpers := 0, attempts := 1, signatures := 1 }] ∧
  y.2.short = [(v, 1)] ∧ (v 0).d.task.signers = S.toFinset ∧ Opened z y.1.1 S S [0] true 4 ∧ OnlySilence y.1
/-- No party is corrupt. On a batch among the parties S with two signers T and one helper, a four-round phase on one attempt runs
to its end with no finding, and the coordinator keeps it and counts one valid signature. The attempt has a pick, each party of S
holds its shares o in a ready run of the batch's task, of which the setup allows one, and the verdict of Fallback/Calm on these shares is 1. The value linked tells
whether the helper was within reach at the request. -/
def SignsBesideHelper (limit : ℕ) (linked : Bool) : Prop := ∃ (G : Setup) (B : Cheaters G) (n : ℕ) (g : Tables) (y : RunSummary G × Memory G)
  (z : GameState G) (S T : List (Party G)) (v : ℕ → Phase G), G.Ok ∧ G.corrupt = ∅ ∧ G.maxBatches = 1 ∧ Passive B ∧ Walks B n limit g y z ∧
  y.2.log = [{ msg := [], four := true, linked := linked, finding := false, helpers := 1, attempts := 1, signatures := 1 }] ∧
  y.2.short = [(v, 1)] ∧ (v 0).d.task.parties = S.toFinset ∧ (v 0).d.task.signers = T.toFinset ∧ #T.toFinset = 2 ∧
  Opened z y.1.1 S T [0] true 4 ∧ OnlySilence y.1 ∧ let A := g (.a (v 0).key.rho)
  ∃ wt p o, (v 0).digits A 0 = some wt ∧ Picked g (v 0).d.task.row ((v 0).key.pk A) (v 0).msg wt p ∧ hiddenVerdict (v 0) p o = 1 ∧
    ∀ j ∈ S, ∃ r ∈ z.2.runs, r.party = j ∧ r.own.2 = o j ∧ r.transcript.task = (v 0).d.task ∧ ∃ q, r.result = some (some q)
/-- Below the limit, with the helper within reach: the premises of CalmPhasesTrue on a kept phase and its attempt are met. -/
def SignsAmongHonest : Prop := SignsBesideHelper 2 true
/-- At the limit 0 the rule gives six rounds if the helper is within reach. With the helper declared out of reach it gives four. -/
def FourPastTheLimit : Prop := SignsBesideHelper 0 false
end MoulinHelped.Fallback.Witness
