import Ml87.Glaze.MoulinUnaided.Witness.EngineWireRelay
import Ml87.Glaze.Centred.Game.Statement.EngineWire
import Ml87.Glaze.Centred.Game.Statement.Honest
-- A copy of `Glaze.Centred.Game.Statement.Relayed` at the constants of ML-DSA-87.
/-! # Terms for honest runs on the engine -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Classical OnEngine
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {R : ℕ}

/-- The number of an order. -/
def Order.code (B : Order Γ) : ℕ := B.blocks + 2 ^ 16 * B.row + 2 ^ 24 * B.name.elim 0 fun d => 1 + ∑ i, (d i).val * 256 ^ i.val
/-- The task of a pool on the order `B` among `S`. -/
def OnEngine.Witness.poolTask (S : Finset (Party Γ.ρ)) (B : Order Γ) : Moulin.Engine.Task (setup Γ C R) := ⟨.batch S 0 B.code 4⟩
variable (C R) in
/-- The joined game, where the network wins if it returns a signature that the verifier accepts. -/
@[reducible] def OnWire.Witness.wiredSigning {P : Above Γ} (M : Model P.scheme) (J : Job Γ) : MoulinUnaided.Engine.Rest (setup Γ C R) (Option Sig) :=
  let K := rest C R M
  ⟨K.σ, K.Z, K.Q, K.I, K.W, K.T, K.V, K.R, K.ν, K.init, K.answer, K.takes, K.enter, fun σ g => (decide ·) <$> returns J.M (fun ok _ => ok) σ g⟩

end Glaze.Game
