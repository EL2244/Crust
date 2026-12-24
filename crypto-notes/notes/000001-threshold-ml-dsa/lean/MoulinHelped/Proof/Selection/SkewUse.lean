import Common.Laws
import MoulinMajority.Proof.Skew
import MoulinHelped.Model.MacField
noncomputable section
namespace MoulinHelped.Bound
open Classical Finset

theorem skew_count {α : Type} [DecidableEq α] {b : ℕ} (fam : List (Finset α)) (Bl : Finset α)
    (h2 : ∀ A ∈ fam, #A ≤ 2)
    (hB : ∀ i (hi : i < fam.length), ∃ B : Finset α, #B ≤ b ∧ Disjoint fam[i] B ∧ ∀ h (hh : h < i), ¬ Disjoint fam[h] B)
    (hlast : #Bl ≤ b) (hmeet : ∀ A ∈ fam, ¬ Disjoint A Bl) : fam.length + 1 ≤ (b + 2).choose 2 := by
  choose! Bf hBf using hB
  let A : Fin (fam.length + 1) → Finset α := fun i => if h : i.val < fam.length then fam[i.val] else ∅
  let B : Fin (fam.length + 1) → Finset α := fun i => if h : i.val < fam.length then Bf i.val else Bl
  refine MoulinMajority.skew A B (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun h i hhi => ?_)
  · simp only [A]; split_ifs with h
    · exact h2 _ (List.getElem_mem h)
    · simp
  · simp only [B]; split_ifs with h
    · exact (hBf i.val h).1
    · exact hlast
  · simp only [A, B]; split_ifs with h
    · exact (hBf i.val h).2.1
    · exact disjoint_empty_left _
  · have hh : h.val < fam.length := by have := i.isLt; have : h.val < i.val := hhi; omega
    simp only [A, B, dif_pos hh]
    split_ifs with hi
    · exact not_disjoint_iff_nonempty_inter.1 ((hBf i.val hi).2.2 h.val hhi)
    · exact not_disjoint_iff_nonempty_inter.1 (hmeet _ (List.getElem_mem hh))
end MoulinHelped.Bound
