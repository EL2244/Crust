import Glaze.Game.Proof.Engine.Wire
import Glaze.Game.Quantum.At228.Statement.EngineWire
import Glaze.Game.Quantum.At228.Proof.Engine.Top
import MoulinUnaided.Proof.EngineWire.JoinTop
import Glaze.Game.Proof.Engine.WireTop
/-! # The join, given the step from real messages to the ideal coins -/
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (Above ToCoins forgery reduce setup total total_mono)
end Glaze.Game.At228.OnEngine
namespace Glaze.Game.At228.OnWire
export Glaze.Game.OnWire (ToCoins forgery reduce total total_mono)
end Glaze.Game.At228.OnWire
noncomputable section
namespace Glaze.Game.At228.OnWire
open Common hiding Vec
open Common.Threshold Function Classical OnEngine
open Finset hiding image
open Moulin.Engine (Top Mid crs nth)
open MoulinUnaided.EngineWire (Suite naming Bounded Blind)
open MoulinUnaided.EngineWire.Join (netMark serve_weight calls_compiling calls_wire)
open MoulinUnaided.Joined (ideal_eq serve_calls via_calls Cnt cnt_crs)
open MoulinUnaided.JoinedReal (cnt_trapdoors cnt_shared)
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {R : ℕ} {P : Above Γ} {M : Model P.scheme} {Φ : Suite (setup Γ C R)} {r : ℕ}

attribute [local irreducible] reduce total forgery Law.Calls in
theorem joined (h : ToCoins) : Joined := fun hU Γ C R n Qr Φ r U j A m q hS hC hB hA => by
  have T : 2 ≤ Γ.ρ.T := by
    have := hS.row; revert this; generalize Γ.ρ = ρ; revert ρ; decide
  have t := h Γ _ _ C R Φ r A m q hS.row ((card_le_card hC).trans_lt (by rw [U.2]; omega)) hB
  have u := hU Γ C n Qr U j (reduce r A) hS hC (t.2 _ _ hA)
  exact ⟨t.1.trans (total_mono ((advantage_glaze ..).trans_le u.1)), u.2⟩

end Glaze.Game.At228.OnWire
