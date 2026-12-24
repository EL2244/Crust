import Pingo.Statement.Engine
import Pingo.Engine.Statement.Honest
/-! A plan fits the setting in which the protocol runs the engine, so the claim that an honest run passes reaches it. -/
noncomputable section
namespace Pingo.Engine.Witness
open Classical

theorem fits_protocol {Γ : Family} (κ : Arith Γ) (C : Finset (Party Γ)) (known : (κ.setting C).Table) (L : Pingo.Layout Γ) :
    ∃ p : (κ.setting C).Plan, p.Fits ∧ p.known = known ∧ p.L = κ.lay L :=
  ⟨⟨known, κ.lay L, fun _ => 0, fun ν => (L, ν), fun _ m => m⟩, ⟨fun _ => rfl, fun _ _ k => if_pos k⟩, rfl, rfl⟩

end Pingo.Engine.Witness
