import Moulin.IdealSigner.Statement.Strong
/-! # The count form, on lists -/
namespace Moulin.IdealSigner.Strong
open Common Classical

theorem pigeon (l : List Entry) (p : Entry → Bool) (S : Finset Sig) (h : l.countP p < S.card) :
    (∃ s ∈ S, ∀ x ∈ l, ¬ (p x ∧ x.ct = s.ct)) ∨ ∃ s ∈ S, ∃ s' ∈ S, s'.ct = s.ct ∧ s' ≠ s := by
  by_contra c
  obtain ⟨old, apart⟩ := not_or.1 c
  have inj : Set.InjOn Sig.ct S := fun a ha b hb e => by_contra fun n => apart ⟨b, hb, a, ha, e, n⟩
  have sub : S.image Sig.ct ⊆ ((l.filter p).map Entry.ct).toFinset := fun x hx => by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
    by_contra n
    exact old ⟨s, hs, fun e he c => n (List.mem_toFinset.2 (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, c.1⟩, c.2⟩))⟩
  have := (Finset.card_image_of_injOn inj).symm.le.trans ((Finset.card_le_card sub).trans (List.toFinset_card_le _))
  rw [List.length_map, ← List.countP_eq_length_filter] at this
  omega
theorem count : Count := fun new l msg mu S h => by
  cases new <;> simpa only [New, decide_eq_true_eq] using pigeon l _ S h
end Moulin.IdealSigner.Strong
