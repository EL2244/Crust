import Ml87.Glaze.MoulinUnaided.Statement.EngineCompiled
import Ml87.Glaze.MoulinUnaided.Proof.EngineDrawnSpec
-- A part of `MoulinUnaided.Statement.EngineCompiled`, with no constant changed.
/-! # A premise and two facts on the compiler

These are steps of the proofs of `Game.OnWire.ToCoins`, of its form for generated keys and of `Game.OnWire.Small`, and no claim reads them. -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {α : Type}

/-- The later protocol reads dealt points at receivers alone. -/
def Blind (K : Rest G α) : Prop := ∀ v (e : Outputs G) (y : Party G → Dealt) w,
  K.enter v { e with given := fun j => if j ∈ e.t.new then e.given j else y j } w = K.enter v e w
/-- The names suit the engine's bound. -/
def Names : Prop := ∀ (G : Setup) (L : Limits), G.Ok → (naming L G).Ok
/-- With tags of 256 bits the guesses cost under `2^-149` at `2^72` messages and `2^180` calls of `G`. -/
def Figure : Prop := ∀ (G : Setup) (Γ : Suite G) (n q : ℕ), Fintype.card Γ.Tag = 2 ^ 256 → n ≤ 2 ^ 72 → q ≤ 2 ^ 180 →
  guesses Γ n q ≤ 1 / 2 ^ 149
end MoulinUnaided.EngineWire
