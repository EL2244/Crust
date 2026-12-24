import Refine.MoulinMajorityFull.Proof.DealAdd
import Refine.MoulinMajorityFull.Proof.PackedSumsNew
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std

theorem length_filter_not_mem (l t : List U8) (hl : l.Nodup) (ht : t.Nodup) (hsub : ∀ x ∈ t, x ∈ l) :
    (l.filter (fun x => decide (x ∉ t))).length + t.length = l.length := by
  have h1 := List.length_eq_length_filter_add (l := l) (fun x => decide (x ∈ t))
  have h2 : (l.filter (fun x => decide (x ∈ t))).length = t.length := by
    apply le_antisymm
    · exact (List.subperm_of_subset (hl.filter _) (fun x hx => by simpa using (List.mem_filter.1 hx).2)).length_le
    · exact (List.subperm_of_subset ht (fun x hx => List.mem_filter.2 ⟨hsub x hx, by simpa using hx⟩)).length_le
  have h3 : l.filter (fun x => !decide (x ∈ t)) = l.filter (fun x => decide (x ∉ t)) := by
    apply List.filter_congr; intro x _; simp
  rw [h3] at h1; omega

theorem count_filter_ne (l : List U8) (hl : l.Nodup) (d : U8) (hd : d ∈ l) :
    (l.filter (fun x => decide (x ≠ d))).length + 1 = l.length := by
  have := length_filter_not_mem l [d] hl (List.nodup_singleton d) (by simpa using hd)
  have e : l.filter (fun x => decide (x ∉ [d])) = l.filter (fun x => decide (x ≠ d)) := by
    apply List.filter_congr; intro x _; simp
  rw [e] at this; simpa using this

theorem filter_ne_of_not_mem (l : List U8) (d : U8) (hd : d ∉ l) : l.filter (fun x => decide (x ≠ d)) = l := by
  rw [List.filter_eq_self]; intro x hx; simp; intro e; exact hd ((map_val_injective e) ▸ hx)

theorem fixing_len (seats : List U8) (hsn : seats.Nodup) (dg q : ℕ) (dealer : U8) :
    ((seats.filter (fun x => decide (x ≠ dealer))).filter (fun y => decide (y ∉ toldB seats dg q dealer))).length ≤ dg + 1 := by
  set O := (seats.rotate q).take (seats.length - dg - 1) with hO
  have hOn : O.Nodup := ((List.nodup_rotate).2 hsn).sublist (List.take_sublist _ _)
  have hOl : O.length = seats.length - dg - 1 := by simp [hO]; omega
  have hOs : ∀ x ∈ O, x ∈ seats := fun x hx => List.mem_rotate.1 (List.mem_of_mem_take hx)
  have hon : (seats.filter (fun x => decide (x ≠ dealer))).Nodup := hsn.filter _
  have htl := toldB_sub seats dg q dealer
  unfold toldB
  dsimp only
  rw [← hO]
  by_cases hd : dealer ∈ seats
  · have hc := count_filter_ne seats hsn dealer hd
    by_cases hdo : dealer ∈ O
    · rw [if_pos hd, if_pos hdo]
      have htn : (O.filter (fun x => decide (x ≠ dealer))).Nodup := hOn.filter _
      have hsub : ∀ x ∈ O.filter (fun x => decide (x ≠ dealer)), x ∈ seats.filter (fun x => decide (x ≠ dealer)) := by
        intro x hx; rw [List.mem_filter] at hx ⊢; exact ⟨hOs x hx.1, hx.2⟩
      have := length_filter_not_mem _ _ hon htn hsub
      have hc2 := count_filter_ne O hOn dealer hdo
      omega
    · rw [if_pos hd, if_neg hdo]
      have htn : (O.drop 1).Nodup := hOn.sublist (List.drop_sublist _ _)
      have hsub : ∀ x ∈ O.drop 1, x ∈ seats.filter (fun x => decide (x ≠ dealer)) := by
        intro x hx; rw [List.mem_filter]
        have hxO := List.mem_of_mem_drop hx
        exact ⟨hOs x hxO, by simp; intro e; exact hdo ((map_val_injective e) ▸ hxO)⟩
      have := length_filter_not_mem _ _ hon htn hsub
      simp only [List.length_drop] at this
      omega
  · rw [if_neg hd, filter_ne_of_not_mem seats dealer hd]
    have := length_filter_not_mem seats O hsn hOn hOs
    omega
end Refine.MoulinMajorityFull.Packed
