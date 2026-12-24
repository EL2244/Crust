import MoulinUnaided.Carries.Statement.EngineShared
import MoulinUnaided.Carries.Statement.EngineWire
import MoulinUnaided.Statement.EngineCompiled
/-! # `MoulinUnaided.Statement.EngineCompiled`, read on the engine with carries

Each definition is the one of that file without the last letter `C`. Its model, ideal parts and limits are stated there, and those
of carries in `MoulinUnaided.Carries.Statement`. A name in a comment means the copy where there is one. Only the claims below are
repeated. Both claims are steps of proofs and have no top. -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine (Rest)
open MoulinUnaided.Engine.Shared (Naming)
variable {G : Setup} {α : Type} {F : Face G} {Γ : Suite G} (L : Limits)

/-- **An adversary on real messages gives one in the engine's network.** -/
def CompilesC : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (ρ : Rules G) (Γ : Suite G) (L : Limits)
  (A : Attacker K.face Γ α) n q, G.Ok → ρ.Ok → Blind K → Bounded A n q → let P := K.after ρ.lay
  chanceC ρ L P A ≤ (Engine.Shared.gameC (naming L G) ρ P).chance (compile L A) + costC ρ L P A n q
/-- **So the engine on real messages realizes ideal preprocessing.** The trapdoors lie in the matrices that the compiler
plants, and the solvers run the written draw `D` in the final call of the functionality. -/
def RealizesC : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (D : Engine.Draw K) (ρ : Rules G) (Γ : Suite G) (L : Limits)
  (A : Attacker K.face Γ α) n q, G.Ok → ρ.Ok → Blind K → Bounded A n q → D.Right ρ.lay →
  let P := D.after ρ.lay; let ν := naming L G; let B := compile L A
  chanceC ρ L (K.after ρ.lay) A ≤ Engine.Shared.trapdoorTermsC ν ρ P B + soundnessError ρ.nb + factor ρ.nb *
    (Engine.Shared.hidingTermsC ν ρ P B + P.ideal.chance ((Engine.Shared.simulatorC ν ρ).run B)) + costC ρ L (K.after ρ.lay) A n q
end MoulinUnaided.EngineWire
