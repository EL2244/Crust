import Rejected.BoxesAux
open Finset Real
namespace Rejected
noncomputable section
open Classical

namespace Boxes

theorem prob_congr {α : Type} {s : Finset α} {p p' : α → Prop} (h : ∀ x ∈ s, p x ↔ p' x) :
    prob s p = prob s p' := by
  unfold prob
  rw [filter_congr h]

theorem prob_eq {α : Type} {s : Finset α} {p : α → Prop} (t : Finset α) (h : ∀ x, x ∈ t ↔ x ∈ s ∧ p x) :
    prob s p = (t.card : ℝ) / s.card := by
  unfold prob
  congr 3
  ext x; rw [mem_filter, h]

theorem prob_pi {I α : Type} [Fintype I] (S T : I → Finset α) (h : ∀ i, T i ⊆ S i) :
    prob (Fintype.piFinset S) (fun y => ∀ i, y i ∈ T i) = ∏ i, ((T i).card : ℝ) / (S i).card := by
  rw [prob_eq (Fintype.piFinset T) (fun y => by
    simp only [Fintype.mem_piFinset]; exact ⟨fun a => ⟨fun i => h i (a i), a⟩, fun a => a.2⟩)]
  rw [Fintype.card_piFinset, Fintype.card_piFinset, prod_div_distrib]
  push_cast; rfl

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I]

theorem prob_flags (S P : I → Finset (ZMod q)) (h : ∀ i, P i ⊆ S i) (β : I → Bool) :
    prob (Fintype.piFinset S) (fun y => ∀ i, β i = decide (y i ∉ P i))
      = ∏ i, (if β i then ((S i).card : ℝ) - (P i).card else (P i).card) / (S i).card := by
  rw [prob_congr (p' := fun y => ∀ i, y i ∈ part (S i) (P i) (β i)), prob_pi S _ fun i => part_subset (h i) _]
  · exact prod_congr rfl fun i _ => by rw [card_part (h i)]
  · intro y hy
    have hy' : ∀ i, y i ∈ S i := Fintype.mem_piFinset.1 hy
    exact forall_congr' fun i => by rw [mem_part (h i)]; exact ⟨fun a => ⟨hy' i, a⟩, fun a => a.2⟩

end Boxes

end
end Rejected
