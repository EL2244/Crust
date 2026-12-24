import MoulinMajority.Sealed.Adaptive.Proof.Inner.SessionsBegin
/-! # What one move changes in the runs and tags of the game -/
noncomputable section
namespace MoulinMajority.Adaptive.Approvals
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup}
def early (z : GameState G) : List (Party G × Transcript G) := z.1.runs.map fun a => (a.party, a.transcript)
def late (z : GameState G) : List (Party G × Transcript G) := z.2.runs.map fun a => (a.party, a.transcript)
def pubs (z : GameState G) : List (Party G × KeyInfo) := z.2.stored.map fun y => (y.1, y.2.1)
/-- Each new tag after the commit point is one of party and transcript a. -/
def Fresh (z z' : GameState G) (a : Party G × Transcript G) : Prop := ∀ τ ∈ z'.2.tags, τ ∈ z.2.tags ∨ (τ.1, τ.2.1) = a
variable [Bad]
/-- At the oracles o the move x may lead from z to z' with the reply y. -/
def Does (o : Oracles) (x : Move G) (z : GameState G) (y : x.Reply) (z' : GameState G) : Prop := (y, z') ∈ (fixed o (Sessions.core x z)).support
def honest (t : Task G) : Finset (Party G) := (t.parties ∪ t.receivers) \ G.corrupt
/-- A move starts or moves the run of a standing party, or changes no transcript. -/
def Moved : Move G → GameState G → GameState G → Prop
  | .start j t, z, z' => z'.2 = z.2 ∧ (early z' = early z ∨ early z' = early z ++ [(j, ⟨t, []⟩)] ∧ t.Ok ∧ j ∈ honest t)
  | .reply e r _, z, z' => early z' = early z ∧ z'.2 = z.2 ∨ ∃ j d, let a := (j, (⟨d.task, r :: d.past⟩ : Transcript G))
      (early z)[e]? = some (j, d) ∧ j ∉ G.corrupt ∧ early z' = (early z).set e a ∧
        (z'.2 = z.2 ∨ late z' = late z ++ [(j, a.2.afterCommit)] ∧ Fresh z z' (j, a.2.afterCommit))
  | .abort _, z, z' => early z' = early z ∧ z'.2 = z.2
  | .online (.next e r _), z, z' => z'.1 = z.1 ∧ (z' = z ∨ ∃ j d, let a := (j, (⟨d.task, r :: d.past⟩ : Transcript G))
      (late z)[e]? = some (j, d) ∧ j ∉ G.corrupt ∧ late z' = (late z).set e a ∧ Fresh z z' a)
  | .online (.sign e ts m), z, z' => z'.1 = z.1 ∧ (z' = z ∨ ∃ j d, let a := (j, (⟨d.task, { request := (ts, m) } :: d.past⟩ : Transcript G))
      (late z)[e]? = some (j, d) ∧ j ∉ G.corrupt ∧ (∃ S key K, d.task = .batch S key K) ∧ late z' = late z ++ [a] ∧ Fresh z z' a)
  | .look, z, z' | .online .look, z, z' | .online (.ora _), z, z' => z' = z
end MoulinMajority.Adaptive.Approvals
