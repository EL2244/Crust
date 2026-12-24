import Ml87.Glaze.MoulinUnaided.Statement.EngineDrawn
import Ml87.Glaze.MoulinUnaided.Proof.EngineSharedSpec
-- A part of `MoulinUnaided.Statement.EngineDrawn` and `MoulinUnaided.Statement.EngineSharedDrawn`, with no constant changed.
/-! # The engine's bound with a written draw

These are steps of the proofs of `Game.OnEngine.ToCoins`, `Game.OnWire.ToCoins` and their forms for generated keys, and no claim reads them. -/
noncomputable section
namespace MoulinUnaided.Engine
open Classical Moulin.Engine Common
variable {G : Setup} {α : Type} {K : Rest G α} (R : Draw K) (lay : Task G → Layout G)

/-- On a consistent account the program acts as the redraw followed by the entry of the outputs. The bare conditional draw meets this, so
it sets no cost. -/
def Draw.Right : Prop := ∀ v a u out coins w T, K.takes a.t w → Consistent lay coins a u out →
  lazyT K.ν (R v a u out w) T =
    (given prior (a.Agrees u)).bind fun u' => lazyT K.ν (K.enter v (honestPart (a.entry u' out)) w) T
/-- The bound, with solvers and an ideal game that run the written draw. Each party has one matrix `W`. -/
def ClaimDrawn : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (R : Draw K) (ρ : Rules G)
  (A : K.I × Crs G → Prog (Move K.face) Move.Reply α), G.Ok → ρ.Ok → R.Right ρ.lay → let P := R.after ρ.lay
  (P.real ρ).chance A ≤ P.trapdoorTerms ρ A + soundnessError ρ.nb +
    factor ρ.nb * (P.hidingTerms ρ A + P.ideal.chance ((simulator ρ).run A))
/-- The bound, where a naming gives each signer of each task its matrix, with solvers and an ideal game that run
the written draw. -/
def ClaimSharedDrawn : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (R : Draw K) (ρ : Rules G) (ν : Shared.Naming G)
  (A : K.I × Crs ν.N → Prog (Move K.face) Move.Reply α), G.Ok → ν.Ok → ρ.Ok → R.Right ρ.lay → let P := R.after ρ.lay
  (Shared.game ν ρ (K.after ρ.lay)).chance A ≤ Shared.trapdoorTerms ν ρ P A + soundnessError ρ.nb +
    factor ρ.nb * (Shared.hidingTerms ν ρ P A + P.ideal.chance ((Shared.simulator ν ρ).run A))
end MoulinUnaided.Engine
