import Block.Engine.Proof.Reductions
import Block.Engine.Statement.Shared
open _root_.Common Common.Coin Moulin MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine.Shared
open Classical Finset
open _root_.Common (ofCoins)
open _root_.Common (Layer Game Nothing)
open _root_.Common.Hop (lower)
variable {G : Setup} {F : Face G} {α β ι : Type}

variable (ν : Naming G)

variable (ρ : Rules G) (S : Engine.Task G → Crs G)
variable (K : After F α)

variable (A : F.I × Crs ν.N → Common.Prog (Move F) Move.Reply α)
def Realizes : Prop := ∀ (G : Setup) (F : Face G) (α : Type) (ν : Naming G) (K : After F α) (ρ : Rules G) A, G.Ok → ν.Ok → ρ.Ok →
  K.IdealRules ρ.lay → (game ν ρ K).chance A ≤
    trapdoorTerms ν ρ K A + soundnessError ρ.nb + factor ρ.nb * (hidingTerms ν ρ K A + K.ideal.chance ((simulator ν ρ).run A))
end MoulinBlock.Engine.Shared
