import Moulin.Proof.Signer.Engine.LinkWitWalk
import MoulinHelped.Fallback.Coordinator
/-! # Witnesses for the fallback from four rounds to six

Each witness is one run of the game beside the coordinator of Fallback/Coordinator. It chooses the table of the oracles and the
draws, and the cheaters' words may depend on the honest parties' draws. Such a run has a chance above 0 in the game of the claims (WalksHappen), and no larger bound from below is claimed. The
log lists the newest phase first.

Witness/LieStatement has a false value that six rounds find. No run meets an attempt that a cheater spoils, an accepted six-round attempt beside
a cheater, a signature after a fallback, a second batch without the cheater, the premise of FailedSetsBounded (no setup has a spare party), the three bounds
Short as a stated clause, a request that the rule cuts as a stated clause, a count that passes a limit or falls back from above 0, two
messages, two kept phases, a six-round phase beside a helper, a packed batch, or a signature with a matrix, key, nonce, MAC key or deposit other
than 0. Each request is for the empty string, which is no formatted message of FIPS 204. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback.Witness
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
open Moulin.Base.Four.Wit.Walk (Walk)
variable {G : Setup}

/-- The cheaters start no batch and open no online phase of either kind. They may run key generation and lie. -/
def Passive (B : Cheaters G) : Prop := ∀ x s, Law.Calls (fun y : Move G =>
  y matches .start _ (.batch ..) | .online (.sign ..) | .online (.fastSign ..)) (B.act x s) 0
/-- At the table g, the coordinator with this limit beside the cheaters B can reach the account y and the state z in n batches,
where an honest party has reported the key. -/
def Walks (B : Cheaters G) (n limit : ℕ) (g : Correct.Tables) (y : RunSummary G × Memory G) (z : GameState G) : Prop := (∀ x, g x ∈ (Ora.law x).support) ∧
  Walk g ((beside B n limit ()).serve (host (mode realHooks fun _ _ _ => pure 0)) GameState.init) (y, z) ∧ ∃ j, (j, y.1.1) ∈ z.2.reports
/-- Each honest party of T has opened a phase on the attempts ts of a batch of the key among S, of the given kind, and has sent
n messages in it. -/
def Opened (z : GameState G) (key : KeyInfo) (S T : List (Party G)) (ts : List ℕ) (four : Bool) (n : ℕ) : Prop := ∀ j ∈ T, j ∉ G.corrupt →
  ∃ a ∈ z.2.runs, a.party = j ∧ (∃ K, a.transcript.task = .batch S.toFinset key K) ∧ a.log.length = n ∧
    ∃ r ∈ a.transcript.past[n - 1]?, r.request.1 = ts ∧ r.fast = four
/-- An event that a last step can find true at the table and at the end of such a run has a chance above 0 in the game of the claims. -/
def WalksHappen : Prop := ∀ (G : Setup) (B : Cheaters G) n limit g y z, Walks B n limit g y z → ∀ last, Walk g (last y z) true →
  0 < (Correct.watched last).chance (beside B n limit)
/-- Each finding lists silent parties and nothing else. In the witnesses it comes from a second batch: the setup allows one batch,
so an honest party refuses the start and stands as silent. -/
def OnlySilence (y : RunSummary G) : Prop := ∀ x ∈ y.2.2.1, x.2.blamed = [] ∧ x.2.disputes = [] ∧ x.2.misfit = none ∧ x.2.silent ≠ []
/-- Under the limit 2, on a batch with no helper, a four-round phase on two attempts runs to its end with no finding and no valid
signature. The rule then gives six rounds for a further attempt, and that phase ends after one message with a finding that names
one party, which is corrupt, and nothing else. No clause says that this party caused the misses, that the request
offered more attempts than the rule took, or that both phases lie on one batch.

In the witness four parties sign and one is corrupt, the request offers three attempts of one batch, the matrix and the key are 0,
and H is constant with challenge 0, which FIPS 204 never gives. The hidden test would reject both attempts with no cheater too. The
corrupt party follows its steps through key generation and the batch. Its words in four rounds depend on honest draws that it cannot
know: it names pads that cancel each honest signer's whole term, and so sets all four sums, the last so that each response is too
long. It answers the opening of six rounds with a word of the wrong kind, which four rounds would find too. -/
def LimitGivesSix : Prop := ∃ (G : Setup) (B : Cheaters G) (n : ℕ) (g : Correct.Tables) (y : RunSummary G × Memory G) (z : GameState G) (S : List (Party G)) (i : Party G),
  G.Ok ∧ Passive B ∧ Walks B n 2 g y z ∧ i ∈ S ∧ i ∈ G.corrupt ∧ y.1.2.2.1 = [(S, { blamed := [i] })] ∧ y.1.2.1.blamed = [i] ∧
  y.2.log = [{ msg := [], four := false, linked := true, finding := true, helpers := 0, attempts := 1, signatures := 0 },
    { msg := [], four := true, linked := true, finding := false, helpers := 0, attempts := 2, signatures := 0 }] ∧
  Opened z y.1.1 S S [0, 1] true 4 ∧ Opened z y.1.1 S S [2] false 1
end MoulinHelped.Fallback.Witness
