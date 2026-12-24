import MoulinUnaided.Statement.EngineShared
import MoulinUnaided.Whole.Commit.Relaxed
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared
def GivesLax : Prop := ∀ (G : Setup) (F : Face G) (α : Type) (ν : Naming G) (K : After F α) (ρ : Rules G) A, G.Ok → ν.Ok →
  ρ.Ok → Maj.Relaxed K ρ.lay True → (game ν ρ K).chance A ≤
    trapdoorTerms ν ρ K A + soundnessError ρ.nb + factor ρ.nb * (hidingTerms ν ρ K A + K.ideal.chance ((simulator ν ρ).run A))
end MoulinUnaided.Engine.Shared
