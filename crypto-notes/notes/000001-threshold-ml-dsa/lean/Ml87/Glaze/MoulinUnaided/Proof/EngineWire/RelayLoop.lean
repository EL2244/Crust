import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.RelayMoves
import Ml87.Glaze.Moulin.Proof.Engine.BaseFlow
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.EnterLoop
-- A copy of `MoulinUnaided.Proof.EngineWire.RelayLoop`, cut to what is used here, with no constant changed.
/-! # The state of the relay -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Witness
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine.Witness.Enter (Hops Stop landed tagged sentOf crew echoAt Deaf Ahead Keeps together_round common_congr held_congr)
variable {G : Setup} {Γ : Suite G} {ρ : Rules G} {s : Crs G} {L : Limits} {β γ : Type}
attribute [local irreducible] ZMod

abbrev Spot (Γ : Suite G) := Desk G × Parties G × Tosses.State Γ.plan
end MoulinUnaided.EngineWire.Witness
