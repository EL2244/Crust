import MoulinUnaided.Carries.Statement
import MoulinUnaided.Refused.Engine.Transfer
/-! # The engine's theorems hold for each last step -/
noncomputable section
namespace MoulinUnaided.Engine
open Common Moulin Moulin.Engine
variable {G : Setup} {α : Type}
set_option linter.auxLemma false
theorem ClaimDrawnC.ending (h : ClaimDrawnC) (K : Rest G α) (l : α → K.σ → Prog K.Z K.V Bool) (R : Draw K) (ρ : Rules G)
    (A : K.I × Crs G → Prog (Move K.face) Move.Reply α) (a : G.Ok) (b : ρ.Ok) (c : R.Right ρ.lay) : let P := R.afterWith ρ.lay l
    (P.realC ρ).chance A ≤ P.trapdoorTermsC ρ A + soundnessError ρ.nb +
      factor ρ.nb * (P.hidingTermsC ρ A + P.ideal.chance ((simulatorC ρ).run A)) :=
  transfer K l R ρ.lay (fun F _ P => ∀ A : F.I × Crs G → Prog (Move F) Move.Reply α, (P.realC ρ).chance A ≤ P.trapdoorTermsC ρ A +
    soundnessError ρ.nb + factor ρ.nb * (P.hidingTermsC ρ A + P.ideal.chance ((simulatorC ρ).run A))) (fun A => h G α (K.ending l) R ρ A a b c) A
end MoulinUnaided.Engine
