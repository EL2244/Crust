import Ml87.Glaze.Moulin.Engine.Reductions
import Ml87.Glaze.Moulin.Proof.Engine.RulesSpec
-- A part of `Moulin.Engine.Reductions`, with no constant changed.
/-! # The engine's bound for a later game that meets the rules of the functionality

This is a step of the proof of `Game.OnEngine.ToCoins`, and no claim reads it. -/
open Common Common.Coin
noncomputable section
namespace Moulin.Engine
variable {G : Setup} {F : Face G} {α : Type} (K : After F α) (ρ : Rules G) (A : F.I × Crs G → Common.Prog (Move F) Move.Reply α)

def After.Bound : Prop := (K.real ρ).chance A ≤
  K.trapdoorTerms ρ A + soundnessError ρ.nb + factor ρ.nb * (K.hidingTerms ρ A + K.ideal.chance ((simulator ρ).run A))
/-- The later game meets these rules, and its verdict does not read the list of tosses. -/
def After.IdealRules (lay : Task G → Layout G) : Prop := ∃ (base : K.σ → Tossed G) (coins : K.σ → Tossed G → K.σ) (takes : Task G → K.σ → Prop),
  Engine.IdealRules 0 K.upper (base ·.1) (fun w c => (coins w.1 c, w.2)) (takes · ·.1) lay ∧
   ∀ a w c, K.last a (coins w c) = K.last a w
def Realizes : Prop := ∀ (G : Setup) (F : Face G) (α : Type) (K : After F α) (ρ : Rules G) A, G.Ok → ρ.Ok → K.IdealRules ρ.lay →
  K.Bound ρ A
end Moulin.Engine
