import Aggregate.Outer.Statement.Entries

open Finset Aggregate.Iop.Decode
open scoped Classical

namespace Aggregate.Iop.Entries

theorem getElem?_rank {l : List ℕ} (hl : l.Pairwise (· < ·)) {o : ℕ} (ho : o ∈ l) :
    l[(l.filter fun x => decide (x < o)).length]? = some o := by
  induction l with
  | nil => simp at ho
  | cons a t ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
    rcases List.mem_cons.1 ho with rfl | ho
    · have : (o :: t).filter (fun x => decide (x < o)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · simp
        · have := h1 x hx
          simp; omega
      rw [this]; rfl
    · rw [List.filter_cons_of_pos (by simpa using h1 o ho), List.length_cons,
        List.getElem?_cons_succ]
      exact ih h2 ho

theorem gives_msgList (call : Call) (s : Shape) (e : Entry) {o : ℕ} (ho : o ∈ e.bm) :
    gives (call.msgList s e) e.bm o = call.message e.r (s.index e.t o) := by
  have hl : (e.bm.sort (· ≤ ·)).Pairwise (· < ·) :=
    ((pairwise_sort e.bm (· ≤ ·)).and (sort_nodup e.bm (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2
  have hc : #{o' ∈ e.bm | o' < o} =
      ((e.bm.sort (· ≤ ·)).filter fun x => decide (x < o)).length := by
    rw [card_def, filter_val, ← sort_eq e.bm (· ≤ ·), Multiset.filter_coe, Multiset.coe_card]
  unfold gives Call.msgList
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, hc, getElem?_rank hl ((mem_sort _).2 ho)]
  rfl

theorem lookup_of_rising {l : List (ℕ × Bytes)} (hl : (l.map Prod.fst).Pairwise (· < ·))
    {j : ℕ} {M : Bytes} (h : (j, M) ∈ l) : l.lookup j = some M := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    obtain ⟨i, M'⟩ := a
    rw [List.map_cons, List.pairwise_cons] at hl
    rcases List.mem_cons.1 h with e | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      simp [List.lookup]
    · have : i < j := hl.1 j (List.mem_map_of_mem (f := Prod.fst) h)
      have hne : (j == i) = false := by simp; omega
      rw [List.lookup_cons, hne]
      exact ih hl.2 h

theorem index_pairs : PairsStmt := by
  intro s n k es call j M hO h5 hp
  cases call with
  | one M' =>
    obtain ⟨⟨c, hc, hj⟩, rfl⟩ := hp
    obtain ⟨o, ho, e⟩ := mem_image.1 hj
    exact ⟨c, hc, o, ho, e, gives_msgList _ s _ ho⟩
  | each pairLists =>
    obtain ⟨pairList, hs, hj⟩ := hp
    obtain ⟨r, hr, er⟩ := List.getElem_of_mem hs
    have er' : pairLists.getD r [] = pairList := by simp [List.getD_eq_getElem?_getD, hr, er]
    have : j ∈ listed (pairLists.getD r []) := by
      rw [er']
      exact List.mem_toFinset.2 (List.mem_map_of_mem (f := Prod.fst) hj)
    rw [h5.2 r hr] at this
    obtain ⟨c, hc, hjc⟩ := mem_biUnion.1 this
    obtain ⟨hc, hcr⟩ := mem_filter.1 hc
    obtain ⟨o, ho, e⟩ := mem_image.1 hjc
    refine ⟨c, mem_range.1 hc, o, ho, e, ?_⟩
    rw [gives_msgList _ s _ ho, e, hcr, Call.message, er', lookup_of_rising (hO.2.2 _ hs).2.1 hj]
    rfl

end Aggregate.Iop.Entries
