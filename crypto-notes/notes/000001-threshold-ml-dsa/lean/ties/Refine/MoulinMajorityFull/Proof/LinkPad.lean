import Refine.MoulinMajorityFull.Proof.Game.Field
import MoulinMajority.Model.Task
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.LinkPad
open Finset
open Moulin.Engine (nth)
variable {G : Setup}

theorem injOn_of_order (seat : ℕ → Party G) (s : Finset ℕ) (hs : ∀ p ∈ s, ∀ q ∈ s, p < q ↔ seat p < seat q) :
    Set.InjOn seat s := by
  intro p hp q hq e
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact lt_irrefl (seat q) (e ▸ (hs p hp q hq).1 h)
  · exact lt_irrefl (seat p) (e ▸ (hs q hq p hp).1 h)

theorem image_erase (seat : ℕ → Party G) (s : Finset ℕ) (hs : ∀ p ∈ s, ∀ q ∈ s, p < q ↔ seat p < seat q)
    (i : ℕ) (hi : i ∈ s) : (s.image seat).erase (seat i) = (s.erase i).image seat := by
  have inj := injOn_of_order seat s hs
  ext y
  simp only [mem_erase, mem_image]
  constructor
  · rintro ⟨hy, p, hp, rfl⟩
    exact ⟨p, ⟨fun e => hy (e ▸ rfl), hp⟩, rfl⟩
  · rintro ⟨p, ⟨hpi, hp⟩, rfl⟩
    exact ⟨fun e => hpi (inj hp hi e), p, hp, rfl⟩

end Refine.MoulinMajorityFull.LinkPad
