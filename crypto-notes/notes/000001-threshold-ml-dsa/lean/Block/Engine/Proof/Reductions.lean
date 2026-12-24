import Block.Engine.Proof.Rules
import Block.Engine.Statement.Reductions
open Common Common.Coin
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (ofLaw)
open Classical Finset
open _root_.Common (ofCoins Two Tab lazyT)
open _root_.Common (Layer Game Nothing Closed odds)
open Common.Hop (lower)
variable {G : Setup} {F : Face G} {α β ι Q' : Type} {R' : Q' → Type}

variable (K : After F α) (ρ : Rules G)

variable (A : F.I × Crs G → Common.Prog (Move F) Move.Reply α)
def After.Bound : Prop := (K.real ρ).chance A ≤
  K.trapdoorTerms ρ A + soundnessError ρ.nb + factor ρ.nb * (K.hidingTerms ρ A + K.ideal.chance ((simulator ρ).run A))

/-- A step on the state and on the table of values drawn so far. -/
def After.step (p : Common.Prog K.Z K.V (β × K.σ)) (T : Tab K.V) : M (β × K.σ × Tab K.V) :=
  ofLaw ((lazyT K.ν p T).map fun r => (r.1.1, r.1.2, r.2))
/-- The later game, with its oracles drawn as they are read. -/
def After.upper : Upper F := ⟨K.σ × Tab K.V, K.step K.init fun _ => none, fun x w => K.step (K.answer x w.1) w.2,
  fun v e w => K.step (K.enter v e w.1) w.2⟩
/-- The later game meets these rules, and its verdict does not read the list of tosses. -/
def After.IdealRules (lay : Task G → Layout G) : Prop := ∃ (base : K.σ → Tossed G) (coins : K.σ → Tossed G → K.σ) (takes : Task G → K.σ → Prop),
  Engine.IdealRules 0 K.upper (base ·.1) (fun w c => (coins w.1 c, w.2)) (takes · ·.1) lay ∧
   ∀ a w c, K.last a (coins w c) = K.last a w
def Realizes : Prop := ∀ (G : Setup) (F : Face G) (α : Type) (K : After F α) (ρ : Rules G) A, G.Ok → ρ.Ok → K.IdealRules ρ.lay →
  K.Bound ρ A
end MoulinBlock.Engine
