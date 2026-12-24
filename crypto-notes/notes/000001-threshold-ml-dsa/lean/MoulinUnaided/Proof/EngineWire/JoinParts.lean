import MoulinUnaided.Statement.JoinedParts
import MoulinUnaided.Proof.EngineWire.Parts
/-! # The join with calls for one part -/
noncomputable section
namespace MoulinUnaided.JoinedReal
open Common Common.Threshold Moulin MoulinUnaided.Joined EngineWire

theorem toSchemeByParts (h : ToScheme) : ToSchemeByParts := fun Q Z C R Γ L n A m q ok hA => by
  have h2 : ∀ x, Prog.Same _ _ := (actAlike _ _ _ (after Q Z C R) (rules n) Γ L A).2
  have e : MoulinUnaided.forgery Q C (reduceParts L n A) = MoulinUnaided.forgery Q C (reduce L n (unparted A)) :=
    ((Prog.Same.right _ fun y => (((run_same _ h2 _).serve _ _).map _).serve _ _).left _).pr _
  have := h Q Z C R Γ L n (unparted A) m q ok hA.bounded
  unfold totalParts
  dsimp only
  rw [chance_parts, cost_parts, (terms_same _ _ _ h2).1, (terms_same _ _ _ h2).2, e]
  exact this
end MoulinUnaided.JoinedReal
