import Glaze.Game.Quantum.Proof.OnNetwork.Lifted
import Glaze.Game.Quantum.At228.Quantum.Statement.OnNetwork
import Glaze.Game.Quantum.At228.Quantum.Proof.Joined.Plan
import Glaze.Game.Quantum.At228.Proof.Engine.WireTop
import Glaze.Game.Quantum.At228.Quantum.Proof.Joined.Calls
import Glaze.Game.Quantum.Proof.OnNetwork.Calls
/-! # The join on the engine's network: the classical calls of the engine's solvers -/
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (Above)
end Glaze.Game.At228.OnEngine
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (Netted)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Joining
export Glaze.Game.Quantum.Joining (Thrifty each_spends)
end Glaze.Game.At228.Quantum.Joining
namespace Glaze.Game.At228.Quantum.Netting
export Glaze.Game.Quantum.Netting (each_spends)
end Glaze.Game.At228.Quantum.Netting
namespace Glaze.Game.At228.Quantum.Sessions
end Glaze.Game.At228.Quantum.Sessions
namespace Glaze.Game.At228.Quantum.Sessions.Paid
export Glaze.Game.Quantum.Sessions.Paid (Flat Fund Solvent pays_add price)
end Glaze.Game.At228.Quantum.Sessions.Paid
noncomputable section
namespace Glaze.Game.At228.Quantum.Netting
open Common hiding Vec
open Common.Threshold Common.Hop Function Classical _root_.Quantum OnEngine Joining
open Moulin.Engine (Setup Face After Crs Top Mid Mode inTop trapdoor)
open MoulinUnaided.Joined (Cnt cnt_mode cnt_real cnt_trapdoor ofCoins_bind')
open Sess (Costs Pays)
open Sessions (Paid.Flat Paid.Fund Paid.price Paid.Solvent)
open Sessions.Paid (pays_add)

variable {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C : Finset (Party Γ.ρ)} {R b a : ℕ} {J : Config P.scheme → ℕ → Prop}
  {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {𝒜 : Netted C R M V} {q d h l r : ℕ} (u : 𝒜.Counts q d h l) (t : Thrifty M C R b a J)
include u t
omit u t
theorem calls_of (hF : Frugal) : NetCalls := by
  intro Γ P oneKey k C R n Qr r U j Z V _ ν 𝒜 q d h l _ u row cap
  obtain ⟨J, t⟩ := hF Γ P.draws oneKey k C R n Qr row cap
  rw [show h + k * 2 ^ (Γ.ρ.N + 2) + 2 ^ 22 * (2 * l + 1) + 2 ^ 17 * n.Qa = k * 2 ^ (Γ.ρ.N + 2) + 2 ^ 22 + 2 ^ 17 * n.Qa + (h + 2 ^ 22 * (2 * l)) by ring]
  exact each_spends ν u t
end Glaze.Game.At228.Quantum.Netting
