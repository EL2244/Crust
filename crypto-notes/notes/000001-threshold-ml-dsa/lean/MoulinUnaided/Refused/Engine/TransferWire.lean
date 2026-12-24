import MoulinUnaided.Refused.Engine.Transfer
import MoulinUnaided.Proof.EngineWire.JoinTop
import MoulinUnaided.Statement.EngineApart
/-! # The theorems on the engine with real messages hold for each last step -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Moulin Moulin.Engine
open MoulinUnaided.Engine (Rest Draw transfer)
variable {G : Setup} {α : Type}
theorem sharedDrawnWith (K : Rest G α) (l : α → K.σ → Prog K.Z K.V Bool) (D : Draw K) (ρ : Rules G) (ν : Engine.Shared.Naming G) (A)
    (hG : G.Ok) (hν : ν.Ok) (hρ : ρ.Ok) (h : D.Right ρ.lay) : let P := D.afterWith ρ.lay l
    (Engine.Shared.game ν ρ P).chance A ≤ Engine.Shared.trapdoorTerms ν ρ P A + Engine.soundnessError ρ.nb +
      Engine.factor ρ.nb * (Engine.Shared.hidingTerms ν ρ P A + P.ideal.chance ((Engine.Shared.simulator ν ρ).run A)) :=
  transfer K l D ρ.lay (fun _ _ P => ∀ A, (Engine.Shared.game ν ρ P).chance A ≤ Engine.Shared.trapdoorTerms ν ρ P A +
    Engine.soundnessError ρ.nb + Engine.factor ρ.nb * (Engine.Shared.hidingTerms ν ρ P A +
      P.ideal.chance ((Engine.Shared.simulator ν ρ).run A))) (fun A => JoinedReal.sharedDrawn (K.ending l) D ρ ν A hG hν hρ h) A
theorem Compiles.ending (h : Compiles) (K : Rest G α) (l : α → K.σ → Prog K.Z K.V Bool) (D : Draw K) (ρ : Rules G) (Γ : Suite G)
    (L : Limits) (A : Attacker K.face Γ α) (n q) (hG : G.Ok) (hρ : ρ.Ok) (hK : Blind K) (hA : Bounded A n q) :
    let P := K.afterWith ρ.lay l
    chance ρ L P A ≤ (Engine.Shared.game (naming L G) ρ P).chance (compile L A) + cost ρ L P A n q :=
  transfer K l D ρ.lay (fun F P _ => ∀ A : Attacker F Γ α, Bounded A n q →
    chance ρ L P A ≤ (Engine.Shared.game (naming L G) ρ P).chance (compile L A) + cost ρ L P A n q)
    (fun A => h G α (K.ending l) ρ Γ L A n q hG hρ hK) A hA
theorem Apart.Compiles.ending (h : Apart.Compiles) (K : Rest G α) (l : α → K.σ → Prog K.Z K.V Bool) (D : Draw K) (ρ : Rules G)
    (Γ : Suite G) (Φ : Wider Γ) (L : Limits) (A : Apart.Cutter K.face Γ α) (n q) (hG : G.Ok) (hρ : ρ.Ok) (hK : Blind K)
    (hA : Apart.Asks A n q) : let P := K.afterWith ρ.lay l
    Apart.chance Φ ρ L P A ≤ (Engine.Shared.game (naming L G) ρ P).chance (compileParts L (Apart.guarded Φ A)) + guesses Γ n q +
      256 * n / Fintype.card Γ.Tag :=
  transfer K l D ρ.lay (fun F P _ => ∀ A : Apart.Cutter F Γ α, Apart.Asks A n q →
    Apart.chance Φ ρ L P A ≤ (Engine.Shared.game (naming L G) ρ P).chance (compileParts L (Apart.guarded Φ A)) + guesses Γ n q +
      256 * n / Fintype.card Γ.Tag) (fun A => h G α (K.ending l) ρ Γ Φ L A n q hG hρ hK) A hA
end MoulinUnaided.EngineWire
