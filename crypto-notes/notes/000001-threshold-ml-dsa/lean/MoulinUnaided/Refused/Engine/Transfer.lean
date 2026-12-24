import MoulinUnaided.Refused.Engine.Ending
/-! # The engine's theorems hold for each last step -/
noncomputable section
namespace MoulinUnaided.Engine
open Common Moulin Moulin.Engine
variable {G : Setup} {α : Type}
@[reducible] def Rest.ending (K : Rest G α) (l : α → K.σ → Prog K.Z K.V Bool) : Rest G α := { K with last := l }
set_option linter.auxLemma false
theorem ending_eq (K : Rest G α) (l) (D : Draw K) (lay) :
    (⟨(K.ending l).face, (K.ending l).after lay, Draw.after (K := K.ending l) D lay⟩ : Σ F : Face G, After F α × After F α) =
      ⟨K.face, K.afterWith lay l, D.afterWith lay l⟩ := by
  delta Rest.afterWith Draw.afterWith Draw.after Rest.after Draw.functionality Rest.functionality Rest.face Rest.Reply
    Rest.Reply.match_1 Draw.functionality.match_1 Rest.functionality.match_1
  rfl
theorem transfer (K : Rest G α) (l) (D : Draw K) (lay) (Φ : (F : Face G) → After F α → After F α → Prop)
    (h : Φ (K.ending l).face ((K.ending l).after lay) (Draw.after (K := K.ending l) D lay)) :
    Φ K.face (K.afterWith lay l) (D.afterWith lay l) :=
  (congrArg (fun t : Σ F : Face G, After F α × After F α => Φ t.1 t.2.1 t.2.2) (ending_eq K l D lay)).mp h
theorem ClaimDrawn.ending (h : ClaimDrawn) (K : Rest G α) (l : α → K.σ → Prog K.Z K.V Bool) (R : Draw K) (ρ : Rules G)
    (A : K.I × Crs G → Prog (Move K.face) Move.Reply α) (a : G.Ok) (b : ρ.Ok) (c : R.Right ρ.lay) : let P := R.afterWith ρ.lay l
    (P.real ρ).chance A ≤ P.trapdoorTerms ρ A + soundnessError ρ.nb +
      factor ρ.nb * (P.hidingTerms ρ A + P.ideal.chance ((simulator ρ).run A)) :=
  transfer K l R ρ.lay (fun F _ P => ∀ A : F.I × Crs G → Prog (Move F) Move.Reply α, (P.real ρ).chance A ≤ P.trapdoorTerms ρ A +
    soundnessError ρ.nb + factor ρ.nb * (P.hidingTerms ρ A + P.ideal.chance ((simulator ρ).run A))) (fun A => h G α (K.ending l) R ρ A a b c) A
end MoulinUnaided.Engine
