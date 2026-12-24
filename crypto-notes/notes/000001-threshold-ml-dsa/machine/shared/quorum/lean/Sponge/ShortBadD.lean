import Sponge.ShortBadC
/-! A bound capped at 1, for FiveBadD. -/
namespace Threshold.Sponge
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y bytesOf unifT)

attribute [local irreducible] front mid wide inner
/-- x if P holds and x ≤ 1, else 1. -/
noncomputable def cap (P : Prop) (x : Rat) : Rat := if P ∧ x ≤ 1 then x else 1
theorem cap_one (P x) : cap P x ≤ 1 := by unfold cap; split; exact ‹_ ∧ _›.2; exact Rat.le_refl
theorem cap_le {P : Prop} (h : P) (x) : cap P x ≤ x := by
  unfold cap
  split
  · exact Rat.le_refl
  · rename_i k; exact Rat.le_of_lt (Rat.not_le.1 fun j => k ⟨h, j⟩)
end Threshold.Sponge
