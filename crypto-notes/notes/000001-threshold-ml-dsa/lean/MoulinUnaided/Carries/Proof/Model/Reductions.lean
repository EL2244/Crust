import MoulinUnaided.Carries.Statement.Solvers
open Common Common.Coin
noncomputable section
namespace Moulin.Engine
open Classical Finset
open _root_.Common (ofCoins Two Tab lazyT)
open _root_.Common (Layer Game Nothing Closed odds)
open Common.Hop (lower)
variable {G : Setup} {F : Face G} {α β ι Q' : Type} {R' : Q' → Type}

variable (K : After F α) (ρ : Rules G)

variable (A : F.I × Crs G → Common.Prog (Move F) Move.Reply α)
def After.BoundC : Prop := (K.realC ρ).chance A ≤
  K.trapdoorTermsC ρ A + soundnessError ρ.nb + factor ρ.nb * (K.hidingTermsC ρ A + K.ideal.chance ((simulatorC ρ).run A))

def RealizesC : Prop := ∀ (G : Setup) (F : Face G) (α : Type) (K : After F α) (ρ : Rules G) A, G.Ok → ρ.Ok → K.IdealRules ρ.lay →
  K.BoundC ρ A
end Moulin.Engine
