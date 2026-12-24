import MoulinHelped.Fallback.Statement
/-! # The fallback: the log holds the attempts that the game counts

The game counts the attempts of each online phase, of either kind, when the least honest signer of the batch opens it. The claim
ties the log to this count. It speaks of cheaters that open no phase of their own, since the game's count does not say who opened
a phase. The cheaters of the runs in Fallback/Witness are of this kind, but no witness states the count of its run. OpeningCounts
reads accepted openings at the least honest signer and the online moves that are no request. A refused request, an opening at another
honest party and the moves before the commit point stand under no clause. The claim bounds the sum of all attempts, and not the
attempts of one kind or on one message. -/
open Common
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback
open Classical Finset Shared.Games Moulin.Proof Correct
variable {G : Setup}

/-- The move opens an online phase. -/
def opensPhase : Move G → Bool | .online (.sign ..) | .online (.fastSign ..) => true | _ => false
/-- Beside cheaters that open no online phase, the game has counted no more attempts at the end of a run than the log holds. -/
def SpentLogged : Prop := ∀ (G : Setup) (B : Cheaters G) n L, G.Ok → (∀ x s, Law.Calls opensPhase (B.act x s) 0) →
  (watched fun y z => pure (decide ((y.2.log.map (·.attempts)).sum < z.2.attemptsSpent))).chance (beside B n L) = 0
/-- A four-round phase that the least honest signer accepts raises the game's count by its attempts. -/
def ShortOpens : Prop := ∀ (G : Setup) (g : Tables) (s : State G) c a pool ts msg x, s.runs[c]? = some a → a.result = some (some pool) →
  a.transcript.task.IsSpender a.party → (ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, pool.image τ ≠ none) ∧ s.attemptsSpent + ts.length ≤ G.maxAttempts ∧
    a.party ∈ a.transcript.task.signers) →
  ∀ u ∈ (fixed g (State.answer realHooks (.fastSign c ts msg x) s)).support, u.2.attemptsSpent = s.attemptsSpent + ts.length
/-- So does a six-round phase. -/
def SixOpens : Prop := ∀ (G : Setup) (g : Tables) (s : State G) c a pool ts msg, s.runs[c]? = some a → a.result = some (some pool) →
  a.transcript.task.IsSpender a.party → (ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, pool.image τ ≠ none) ∧ s.attemptsSpent + ts.length ≤ G.maxAttempts) →
  ∀ u ∈ (fixed g (State.answer realHooks (.sign c ts msg) s)).support, u.2.attemptsSpent = s.attemptsSpent + ts.length
/-- Each online move other than a request to open a phase leaves the count as it is. -/
def OthersKeep : Prop := ∀ (G : Setup) (g : Tables) (x : OnlineMove G) (s : State G), opensPhase (.online x) = false →
  ∀ u ∈ (fixed g (State.answer realHooks x s)).support, u.2.attemptsSpent = s.attemptsSpent
/-- How the online moves change the count. -/
def OpeningCounts : Prop := ShortOpens ∧ SixOpens ∧ OthersKeep
end MoulinHelped.Fallback
