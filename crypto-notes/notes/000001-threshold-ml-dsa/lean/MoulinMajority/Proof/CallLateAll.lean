import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinMajority.Proof.Blame.Alike
noncomputable section
namespace MoulinMajority.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β : Type} {key : KeyInfo × List Bytes}

def Ending (P : β → Prop) : PostCommit G β → Prop
  | .done b => P b | .fail => True | .send _ f => ∀ r e, Ending P (f r e) | .ask _ f => ∀ y, Ending P (f y)
theorem loading_ending (t : Task G) (i key word told) : Ending (fun p : ReadyBatch => ∀ τ, p.image τ ≠ none → told τ ≠ none)
    (openMaskedKey t i key word told) := by
  unfold openMaskedKey
  rw [spread_bind]
  intro _ e
  dsimp only
  cases fit G.point t.parties t.f e
  · trivial
  intro _ e'
  dsimp only
  cases fit G.point t.parties t.f e'
  · trivial
  exact fun A τ h u => h (by simp only [u]; rfl)
end MoulinMajority.ByteBlame.Road
