import Glaze.Game.Quantum.Proof.Wire.Played
import Glaze.Game.Quantum.At228.Quantum.Statement.AllOracles
import Glaze.Game.Quantum.At228.Statement.Whole
import Glaze.Game.Quantum.At228.Quantum.Proof.Joined.Plan
import Glaze.Game.Quantum.At228.Proof.Engine.WireTop
import Glaze.Game.Quantum.At228.Quantum.Proof.Joined.Calls
import Glaze.Game.Quantum.Proof.Wire.Calls
/-! # All oracles in superposition: the classical calls of the engine's solvers -/
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (Above setup)
end Glaze.Game.At228.OnEngine
namespace Glaze.Game.At228.OnWire
export Glaze.Game.OnWire (limits)
end Glaze.Game.At228.OnWire
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (Networked)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Joining
export Glaze.Game.Quantum.Joining (Light Thrifty)
end Glaze.Game.At228.Quantum.Joining
namespace Glaze.Game.At228.Quantum.Sessions
end Glaze.Game.At228.Quantum.Sessions
namespace Glaze.Game.At228.Quantum.Sessions.Paid
export Glaze.Game.Quantum.Sessions.Paid (Flat Fund Solvent costs_via pays_via price)
end Glaze.Game.At228.Quantum.Sessions.Paid
namespace Glaze.Game.At228.Quantum.Tossing
export Glaze.Game.Quantum.Tossing (AllCounts SpendsWith solver_each)
end Glaze.Game.At228.Quantum.Tossing
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.At228.Quantum.Tossing
open Common hiding Vec
open Common.Threshold Common.Hop Function Classical _root_.Quantum OnEngine Joining
open Moulin.Engine (Setup Face After Crs Mode)
open MoulinUnaided.EngineWire (Suite naming wire compiling isHash isStep isMessage onPrim)
open MoulinUnaided.EngineWire.Tosses (Plan State Call)
open MoulinUnaided.Engine.Shared (under trapdoors)
open OnWire (limits)
open Sess (Costs Pays)
open Sessions (Paid.Flat Paid.Fund Paid.price Paid.Solvent)
open Sessions.Paid (pays_via costs_via)

/-! ## The calls of a host on its source -/

variable {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C : Finset (Party Γ.ρ)} {R b a : ℕ} {J : Config P.scheme → ℕ → Prop}
  {Φ : Suite (setup Γ C R)} {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {𝒜 : Networked M Φ V} {q d h l r n : ℕ} (u : AllCounts 𝒜 q d h l)
  (le : a + (2 * h + (b + 1032) * l) ≤ n)
include u le
variable (t : Thrifty M C R b a J)
include t
attribute [local irreducible] trapdoors Light SpendsWith
omit u le t
theorem allCalls_of (hF : Frugal) : AllCalls := by
  intro Γ P oneKey k C R n Qr Φ r U j Z V _ ν 𝒜 q d h l m _ u _ row cap
  obtain ⟨J, t⟩ := hF Γ P.draws oneKey k C R n Qr row cap
  refine solver_each ν u ?_ t
  generalize k * 2 ^ (Γ.ρ.N + 2) = x
  omega
end Glaze.Game.At228.Quantum.Tossing
