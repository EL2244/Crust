import Glaze.Game.Proof.Engine.Defs
import Glaze.Game.Quantum.At228.Statement.Engine
import MoulinUnaided.Proof.Joined.Counts
import Glaze.Game.Proof.Engine.Top
/-! # The join, given the step from the engine to the ideal coins -/
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (Above ToCoins advantage layout reduce total_mono)
end Glaze.Game.At228.OnEngine
noncomputable section
namespace Glaze.Game.At228.OnEngine
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open Moulin.Engine (prior Top Mid crs trapdoor)
open MoulinUnaided.Engine (Consistent honestPart)
open MoulinUnaided.Joined (lazyT_eq ideal_eq real_eq serve_calls via_calls Cnt cnt_crs cnt_trapdoor cnt_answer)
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {R : ℕ} {P : Above Γ} {M : Model P.scheme}
attribute [local irreducible] Prog.Same layout crs trapdoor Moulin.Engine.answer

attribute [local irreducible] reduce Law.Calls

theorem advantage_glaze (n : Numbers) (Qr B) : advantage (P := glaze Γ) (model₃ Γ n.Qa n.Qs Qr) C B = advantage₃ C n Qr B := by
  have ν : (world₃ Γ).env = Env.random (glaze Γ).ν := congrArg Env.random (funext fun
    | .inl _ => rfl | .inr (.inl (.inl _)) => rfl | .inr (.inl (.inr _)) => rfl | .inr (.inr _) => rfl)
  unfold advantage advantage₃
  rw [ν]
theorem joined (h : ToCoins) : Joined := fun hU Γ C R n Qr r U j A hS hC hA => by
  have T : 2 ≤ Γ.ρ.T := by
    have := hS.row; revert this; generalize Γ.ρ = ρ; revert ρ; decide
  have t := h Γ _ _ C R r A hS.row ((card_le_card hC).trans_lt (by rw [U.2]; omega))
  have u := hU Γ C n Qr U j (reduce r A) hS hC (t.2 _ _ hA)
  exact ⟨t.1.trans (total_mono ((advantage_glaze ..).trans_le u.1)), u.2⟩

end Glaze.Game.At228.OnEngine
