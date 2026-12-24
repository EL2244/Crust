import Ml87.Glaze.Centred.Proof.Check.Model
import Ml87.Glaze.Centred.Proof.Check.Zero
import Ml87.Glaze.Centred.Proof.Check.Deal
import Ml87.Glaze.Centred.Proof.Check.Table
-- A copy of `Glaze.Centred.Proof.Check.Listing` at the constants of ML-DSA-87.
/-! # The dealer of a list is sound -/
noncomputable section
namespace Glaze.Game.Centred
open Common hiding Vec
open Common.KeyOnly JointTest Classical
open Finset hiding image
variable {ρ : Row}

theorem passes_zero (h : ρ ∈ rows) (r) : ρ.passes r 0 := (checkDecides _ (sized_mem h r)).1

theorem listSound : ListSound := by
  intro ρ h L cut
  have c : Generated.Checks (L.dealer cut) ρ.passes := fun r x e => by
    obtain ⟨κ, e⟩ := Option.isSome_iff_exists.1 e
    obtain ⟨s, a, b, c, d, f⟩ := checkSound _ (sized_mem h r) x κ e
    rw [show (L.dealer cut).shape r x = κ from congrArg (·.getD 0) e]
    exact ⟨s, a, b, c, d, f.trans (sub_le_sub_left (by norm_num) _)⟩
  refine ⟨sized_mem h, c, fun z => ⟨_, fun d p S r e l i m => c r _ (p S r e l i m), mul_inv_cancel₀ (deal_pos ?_).ne'⟩⟩
  intro S r _ _ i _
  rw [rest_zero z]
  exact passes_zero h r

end Glaze.Game.Centred
