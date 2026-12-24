import Glaze.Game.Quantum.At228.Quantum.Statement.Joined
import Glaze.Game.Quantum.Proof.Sessions.Funds
import Glaze.Game.Quantum.Proof.Joined.Plan
/-! # The join with the engine: what the protocol after the engine pays for its own calls -/
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (Above)
end Glaze.Game.At228.OnEngine
namespace Glaze.Game.At228.Quantum.Joining
export Glaze.Game.Quantum.Joining (Thrifty)
end Glaze.Game.At228.Quantum.Joining
namespace Glaze.Game.At228.Quantum.Sessions.Paid
end Glaze.Game.At228.Quantum.Sessions.Paid
noncomputable section
namespace Glaze.Game.At228.Quantum.Joining
open Common hiding Vec
open Common.Threshold Classical OnEngine Sessions.Paid
open Sess (Costs Pays)
variable {Γ : Setting} {P : Above Γ}

/-- Glaze with its dealer and any draws has such a budget. -/
def Frugal : Prop := ∀ (Γ : Setting) (D : Draws Γ.ρ Γ.R) oneKey k C R (n : Numbers) Qr, Γ.ρ ∈ rows → n.Qa ≤ 2 ^ 72 →
  ∃ J, Thrifty (All.model D oneKey k n Qr) C R (2 ^ 22) (k * 2 ^ (Γ.ρ.N + 2) + 2 ^ 22 + 2 ^ 17 * n.Qa) J
end Glaze.Game.At228.Quantum.Joining
