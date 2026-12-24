import Refine.MoulinHelpedSealed.ChosenMoves.Careful.Statement
import Refine.MoulinHelpedSealed.ChosenMoves.Witness
/-! # Witnesses and controls for the caller that tests the public part

Some run makes a key and moves it past the test, and some run meets the goal on secrets (in the proof, at the end of that run). Both hold at chosen tables and seeds, with no chance above 0, and the proof takes the run of `ChosenMoves/Witness` with its limits.
A start on a part that no honest party stored changes nothing, and no start touches the budget or the caps. A copy and two equal replies take an honest party of a key generation or of a move off its line. No run has all new parties fork beside a good old party. No witness shows a bound below 1. -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves.Careful
open Rust hiding le
open Classical Finset Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Refine.Helped (Tables part slice)
variable {G : Setup}

/-- The world after the network has sent the bids l in order. -/
def ends (X : Tables) (l : List (Party G × Bid)) (seed hedge : Party G → Dig) : World X.K G :=
  l.foldl (fun w x => (move X (.step x.1 0 (.inr x.2)) w).2) ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, seed, hedge, fun _ => {}, false⟩
/-- Fixed bids make a key and move it. -/
def Passes : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (X : Tables) (l : List (Party G × Bid)) (key : KeyInfo) (ρ no : ℕ) (rid : Dig) (seed hedge : Party G → Dig),
  Suits G X.K ∧ T.Codes G ∧ no = code rid ∧ ρ ≠ key.committee ∧ (G.members key.committee).Nonempty ∧ (G.members ρ).Nonempty ∧ Handed (ends X l seed hedge) key ρ no rid
/-- After fixed bids each call has returned, and some guess meets the goal on secrets. -/
def Found : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (X : Tables) (l : List (Party G × Bid)) (seed hedge : Party G → Dig) (a : Guess G),
  Suits G X.K ∧ T.Codes G ∧ (ends X l seed hedge).broke = false ∧ finding a (ends X l seed hedge).read = pure True
/-- Control: a start on a part that matches no stored one gets no answer and changes nothing, and each first call keeps the budget and the caps. -/
def Drops : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (X : Tables) (w : World K G) i run p task period u old new,
  (∀ key, (∀ z ∈ stored w.log, ¬ Matches (part task 5) key z) → move X (.step i run (.inr (.open p task period u (some key) old new))) w = (none, w)) ∧
  ∀ joins, let v := (move X (.step i run (.inr (.open p task period u joins old new))) w).2; Budget w.log → Caps w.log → Budget v.log ∧ Caps v.log
/-- Control: where the round returns a message, a copy and two equal replies take an honest party of a key generation off its line. -/
def Forks : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (X : Tables) (w : World K G) i s rid age (y : Bytes) m s', ¬ w.log.Corrupt i → y.length < 2 ^ 60 →
  (w.bench i).procs 0 = some (.making s false rid age) → (w.bench i).procs 1 = none → (letI := X.ext; moulin_helped.sealed.KeyGen.round s (slice y)) = .ok (.Ok (.Send m), s') →
  let v := [Bid.copy 0 1, .feed 0 (.reply y), .feed 1 (.reply y)].foldl (fun w x => (move X (.step i 0 (.inr x)) w).2) w; let id := Refine.HelpedLayer.digest s'.inner.inner.ch.session
  ¬ Sealed.OnBytes.ChosenMoves.Good v.log i id ∧ Ran v.log (.keygen (G.committee i)) id
/-- The same for an old or a new party of a move. -/
def ForksMoving : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (X : Tables) (w : World K G) i s t rid age (y : Bytes) m s', ¬ w.log.Corrupt i → y.length < 2 ^ 60 →
  (w.bench i).procs 0 = some (.moving s t false rid age) → (w.bench i).procs 1 = none → (letI := X.ext; moulin_helped.sealed.Reshare.round s (slice y)) = .ok (.Ok (.Send m), s') →
  let v := [Bid.copy 0 1, .feed 0 (.reply y), .feed 1 (.reply y)].foldl (fun w x => (move X (.step i 0 (.inr x)) w).2) w; let id := Refine.HelpedLayer.digest s'.inner.ch.session
  ¬ Sealed.OnBytes.ChosenMoves.Good v.log i id ∧ Ran v.log t id
end Refine.MoulinHelpedSealed.ChosenMoves.Careful
