import MoulinMajority.Adaptive.Proof.SplitGood
import MoulinMajority.Adaptive.Static.Proof.AlgShift
/-! # The family of states over the coin of one resharing -/
open MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
namespace MoulinMajority.Adaptive.Apart
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Hand (nextOf RowsAt WholeAt)
open scoped ENNReal
variable {G : Setup}

abbrev Coin := KP × ResharingField.Kq
section
variable (D : Finset (Party G)) (I : SessionId G) (e : Coin)
/-- Dealers outside D that carry the move. -/
def core (t : Task G) : Finset (Party G) := epsilon fun K => K ⊆ t.dealers.toFinset \ D ∧ #K = t.width
/-- The move of the streams of the plain deal that adds e to the coin. -/
def lift (t : Task G) : Table G := letI := Bad.of D; shiftL t false (core D t) (ResharingField.narrow e)
/-- What the move adds to the outputs of party j. -/
def lump (j : Party G) : OutputShares :=
  if j ∈ I.1.parties then Pi.single .checkCoin (zeroOn D I.1.committee j • ResharingField.narrow e) else 0
def bumpW (w : World G) : World G := { w with tables := w.tables.map fun y => (y.1, if y.1 = I then y.2 + lift D e I.1 else y.2) }
def bumpRun (a : OnlineRun G) : OnlineRun G :=
  { a with own := (a.own.1, a.own.2 + if a.transcript.sid = some I then lump D I e a.party else 0) }
def bumpS (s : State G) : State G := { s with runs := s.runs.map (bumpRun D I e) }
def bump (z : Stand G) : Stand G := { z with w := bumpW D I e z.w, s := bumpS D I e z.s }
end

/-- The setting: a fit setup, a set that it bears, and a resharing from the parties S. -/
structure Setting (D : Finset (Party G)) (I : SessionId G) (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) : Prop where
  fit : G.Fit
  bears : G.Bears D
  task : I.1 = .reshare S key ρ
  ok : I.1.Ok
/-- The run names streams with fallen parties alone. -/
def Clean (F : Finset (Party G)) (a : PrepRun G) : Prop := a.party ∉ F → ∀ i ∉ F, a.own.1.named i = none
/-- The move by which an old party outside D lists its share of the coin. -/
def Opening (F D : Finset (Party G)) (I : SessionId G) (S : Finset (Party G)) (s : State G) (c : ℕ) (r : Broadcast G) (p : Private G) : Prop :=
  ∃ a ∈ s.runs[c]?, a.transcript.sid = some I ∧ a.party ∈ S \ D ∧ a.transcript.past.length = 3 ∧
    ∃ P, @Run.take (Bad.of F) G _ _ _ _ _ a s.tags (fun _ => False) r p = some (.inr P)
/-- The coin of session I is drawn and not yet shown. -/
structure Shut (g : Oracles) (D : Finset (Party G)) (I : SessionId G) (S : Finset (Party G)) (z : Stand G) : Prop where
  good : Good g z
  drawn : I ∈ z.w.tables.map (·.1)
  inside : z.fallen ∩ S ⊆ D
  closed : ¬ Opened z.s I (S \ D)
end MoulinMajority.Adaptive.Apart
