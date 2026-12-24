import Refine.MoulinSealedBound.Moves.Witness
import Refine.MoulinMajority.Witness.Party
/-! # The premises can be met -/
noncomputable section
namespace Refine.MoulinSealedBound.Moves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting)
open MoulinMajority.Sealed.OnBytes.Moves MoulinMajority.Sealed.OnBytes.Moves.Making
open MoulinMajority.Sessions (types)
open Refine.Moulin (Tables Laid Formed part keyHashAt ShareIs)
variable {G : Setup}
set_option exponentiation.threshold 2100
/-- Two committees of four machines, of which the first of each is corrupt. -/
def eight : Setup := ⟨8, 2 ^ 64, 2 ^ 23, 2 ^ 64, 1, 2 ^ 64, {⟨0, by norm_num⟩, ⟨4, by norm_num⟩}, fun j => j.val / 4, fun j => j.val % 4 + 1, fun _ => 3, fun _ => .c32⟩
theorem eight_off {ρ : ℕ} (h : 1 < ρ) : eight.members ρ = ∅ := eq_empty_of_forall_notMem fun j m => by
  have a : j.val / 4 = ρ := (mem_filter.1 m).2
  have : j.val < 8 := j.2
  omega
theorem eight_laid : Laid eight := by
  refine ⟨⟨fun j => ⟨Nat.le_add_left .., by show j.val % 4 + 1 ≤ 128; omega⟩, fun ρ => ⟨fun a ha b hb h => ?_, ?_⟩⟩, fun ρ => ?_⟩
  · have u : a.val / 4 = ρ := (mem_filter.1 ha).2
    have v : b.val / 4 = ρ := (mem_filter.1 hb).2
    have h : a.val < b.val := h
    show a.val % 4 + 1 < b.val % 4 + 1; omega
  all_goals rcases ρ with _ | _ | ρ
  · exact ⟨by decide, .inr ⟨le_rfl, by decide, rfl⟩⟩
  · exact ⟨by decide, .inr ⟨le_rfl, by decide, rfl⟩⟩
  · rw [eight_off (by omega)]; exact ⟨by simp, .inl rfl⟩
  · decide
  · decide
  · rw [eight_off (by omega)]; simp
theorem met_holds : Met := fun wide => by
  refine ⟨eight, ⟨fun _ => List.replicate 96 0, .ofNat 256⟩, Refine.Moulin.Witness.scheme,
    ⟨eight_laid, fun _ => List.length_replicate, Refine.Moulin.Witness.sized, fun _ => List.length_replicate, wide⟩, ⟨fun _ => List.length_replicate, fun a ⟨i, hi⟩ b ⟨j, hj⟩ e => ?_⟩,
    ⟨⟨eight_laid.ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves, eight]⟩, by norm_num [own, eight]⟩, rfl, by decide,
    fun ρ h => by interval_cases ρ <;> decide, ⟨fun j _ => .ofNat 256 j.val, fun i j e => ?_⟩, fun _ _ => ⟨Subset.rfl, (by decide : (eight.members 0).Nonempty), (by decide : 3 ≤ #(eight.members 0)), one_ne_zero, rfl, by decide⟩⟩
  · have u : i.val / 4 = a := (mem_filter.1 hi).2
    have v : j.val / 4 = b := (mem_filter.1 hj).2
    have : i.val < 8 := i.2; have : j.val < 8 := j.2
    have := congrArg Fin.val e
    simp only [Fin.val_ofNat] at this; omega
  · have := congrArg Fin.val ((List.replicate_right_inj (by omega)).1 e)
    have a : i.val < 8 := i.2; have b : j.val < 8 := j.2
    simp only [Fin.val_ofNat] at this
    exact Fin.ext (by omega)
end Refine.MoulinSealedBound.Moves
