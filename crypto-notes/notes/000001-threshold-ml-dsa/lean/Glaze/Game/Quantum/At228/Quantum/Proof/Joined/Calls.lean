import Glaze.Game.Quantum.Proof.Joined.Lifted
import Glaze.Game.Quantum.At228.Quantum.Proof.Joined.Plan
import Glaze.Game.Quantum.At228.Proof.Engine.WireTop
import MoulinUnaided.Proof.EngineWire.WholeHost
import Glaze.Game.Quantum.Proof.Joined.Calls
/-! # The join with the engine: the classical calls of the engine's solvers -/
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (Above)
end Glaze.Game.At228.OnEngine
namespace Glaze.Game.At228.OnWire
export Glaze.Game.OnWire (limits)
end Glaze.Game.At228.OnWire
namespace Glaze.Game.At228.Quantum.Joining
export Glaze.Game.Quantum.Joining (each_spends)
end Glaze.Game.At228.Quantum.Joining
namespace Glaze.Game.At228.Quantum.Sessions
end Glaze.Game.At228.Quantum.Sessions
namespace Glaze.Game.At228.Quantum.Sessions.Paid
export Glaze.Game.Quantum.Sessions.Paid (Flat Fund Solvent costs_bind_of_pays costs_right costs_via pays_add pays_via price)
end Glaze.Game.At228.Quantum.Sessions.Paid
noncomputable section
namespace Glaze.Game.At228.Quantum.Joining
open Common hiding Vec
open Common.Threshold Common.Hop Function Classical _root_.Quantum OnEngine
open Moulin.Engine (Setup Face After Crs Top Mid Mode inTop)
open MoulinUnaided.EngineWire (Suite naming wire compiling)
open MoulinUnaided.EngineWire.Join (netMark calls_wire calls_compiling)
open MoulinUnaided.Engine.Shared (Naming under trapdoors)
open MoulinUnaided.Joined (Cnt cnt_mode cnt_real ofCoins_bind')
open MoulinUnaided.JoinedReal (cnt_trapdoors)
open OnWire (limits)
open Sess (Costs Pays)
open Sessions (Paid.Flat Paid.Fund Paid.price Paid.Solvent)
open Sessions.Paid (pays_add pays_via costs_via costs_right costs_bind_of_pays)

variable {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C : Finset (Party Γ.ρ)} {R b a : ℕ} {J : Config P.scheme → ℕ → Prop}
theorem engineCalls_of (hF : Frugal) : EngineCalls := by
  intro Γ P oneKey k C R n Qr Φ r U j Z V _ ν 𝒜 q d h l m g _ u _ row cap
  obtain ⟨J, t⟩ := hF Γ P.draws oneKey k C R n Qr row cap
  rw [show h + k * 2 ^ (Γ.ρ.N + 2) + 2 ^ 22 * (l + 1) + 2 ^ 17 * n.Qa = k * 2 ^ (Γ.ρ.N + 2) + 2 ^ 22 + 2 ^ 17 * n.Qa + (h + 2 ^ 22 * l) by ring]
  exact each_spends ν u t
end Glaze.Game.At228.Quantum.Joining
