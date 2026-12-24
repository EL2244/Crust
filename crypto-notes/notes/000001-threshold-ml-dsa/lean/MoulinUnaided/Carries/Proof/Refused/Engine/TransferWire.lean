import MoulinUnaided.Carries.Proof.EngineWire.JoinTop
import MoulinUnaided.Carries.Statement.EngineApart
import MoulinUnaided.Refused.Engine.TransferWire
/-! # The theorems on the engine with real messages hold for each last step -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Moulin Moulin.Engine
open MoulinUnaided.Engine (Rest Draw transfer)
variable {G : Setup} {α : Type}
theorem sharedDrawnWithC (K : Rest G α) (l : α → K.σ → Prog K.Z K.V Bool) (D : Draw K) (ρ : Rules G) (ν : Engine.Shared.Naming G) (A)
    (hG : G.Ok) (hν : ν.Ok) (hρ : ρ.Ok) (h : D.Right ρ.lay) : let P := D.afterWith ρ.lay l
    (Engine.Shared.gameC ν ρ P).chance A ≤ Engine.Shared.trapdoorTermsC ν ρ P A + Engine.soundnessError ρ.nb +
      Engine.factor ρ.nb * (Engine.Shared.hidingTermsC ν ρ P A + P.ideal.chance ((Engine.Shared.simulatorC ν ρ).run A)) :=
  transfer K l D ρ.lay (fun _ _ P => ∀ A, (Engine.Shared.gameC ν ρ P).chance A ≤ Engine.Shared.trapdoorTermsC ν ρ P A +
    Engine.soundnessError ρ.nb + Engine.factor ρ.nb * (Engine.Shared.hidingTermsC ν ρ P A +
      P.ideal.chance ((Engine.Shared.simulatorC ν ρ).run A))) (fun A => JoinedReal.sharedDrawnC (K.ending l) D ρ ν A hG hν hρ h) A
theorem Apart.CompilesC.ending (h : Apart.CompilesC) (K : Rest G α) (l : α → K.σ → Prog K.Z K.V Bool) (D : Draw K) (ρ : Rules G)
    (Γ : Suite G) (Φ : Wider Γ) (L : Limits) (A : Apart.Cutter K.face Γ α) (n q) (hG : G.Ok) (hρ : ρ.Ok) (hK : Blind K)
    (hA : Apart.Asks A n q) : let P := K.afterWith ρ.lay l
    Apart.chanceC Φ ρ L P A ≤ (Engine.Shared.gameC (naming L G) ρ P).chance (compileParts L (Apart.guarded Φ A)) + guesses Γ n q +
      256 * n / Fintype.card Γ.Tag :=
  transfer K l D ρ.lay (fun F P _ => ∀ A : Apart.Cutter F Γ α, Apart.Asks A n q →
    Apart.chanceC Φ ρ L P A ≤ (Engine.Shared.gameC (naming L G) ρ P).chance (compileParts L (Apart.guarded Φ A)) + guesses Γ n q +
      256 * n / Fintype.card Γ.Tag) (fun A => h G α (K.ending l) ρ Γ Φ L A n q hG hρ hK) A hA
end MoulinUnaided.EngineWire
