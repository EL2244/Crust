import MoulinMajority.Model.Selection
noncomputable section
namespace MoulinMajority
open Classical Finset
variable {G : Setup}

theorem mem_among {l : List (Finset (Party G))} {out e : Finset (Party G)} : e ∈ among l out ↔ e ∈ l ∧ Disjoint e out := by
  simp [among]
theorem among_sublist (l : List (Finset (Party G))) (out : Finset (Party G)) : (among l out).Sublist l :=
  List.filter_sublist
theorem among_among (l : List (Finset (Party G))) (a b : Finset (Party G)) : among (among l a) b = among l (a ∪ b) := by
  unfold among; rw [List.filter_filter]
  exact List.filter_congr fun e _ => by simp [disjoint_union_right, Bool.and_comm]
theorem among_empty (l : List (Finset (Party G))) : among l ∅ = l := by
  unfold among; exact List.filter_eq_self.2 fun e _ => by simp

def apartStep (o : List (Finset (Party G))) (e : Finset (Party G)) : List (Finset (Party G)) :=
  if ∀ x ∈ o, Disjoint e x then o ++ [e] else o
theorem apart_eq (l : List (Finset (Party G))) : apart l = l.foldl apartStep [] := rfl

theorem foldl_apart_prefix (l : List (Finset (Party G))) : ∀ o, ∃ r, l.foldl apartStep o = o ++ r ∧ r.Sublist l := by
  induction l with
  | nil => intro o; exact ⟨[], by simp, List.Sublist.slnil⟩
  | cons a l ih =>
    intro o
    by_cases h : ∀ x ∈ o, Disjoint a x
    · obtain ⟨r, hr, hs⟩ := ih (o ++ [a])
      refine ⟨a :: r, ?_, hs.cons_cons a⟩
      simp only [List.foldl_cons, apartStep, if_pos h, hr, List.append_assoc, List.singleton_append]
    · obtain ⟨r, hr, hs⟩ := ih o
      refine ⟨r, ?_, hs.cons a⟩
      simp only [List.foldl_cons, apartStep, if_neg h, hr]
theorem mem_foldl_apart {l : List (Finset (Party G))} {o : List (Finset (Party G))} {d : Finset (Party G)} (hd : d ∈ o) :
    d ∈ l.foldl apartStep o := by
  obtain ⟨r, hr, -⟩ := foldl_apart_prefix l o
  rw [hr]; exact List.mem_append_left _ hd

theorem apart_sublist (l : List (Finset (Party G))) : (apart l).Sublist l := by
  obtain ⟨r, hr, hs⟩ := foldl_apart_prefix l []
  rw [apart_eq, hr]; simpa using hs

theorem foldl_apart_pairwise (l : List (Finset (Party G))) : ∀ o, o.Pairwise Disjoint → (l.foldl apartStep o).Pairwise Disjoint := by
  induction l with
  | nil => intro o h; simpa using h
  | cons a l ih =>
    intro o h
    simp only [List.foldl_cons]
    apply ih
    unfold apartStep
    split_ifs with hx
    · rw [List.pairwise_append]
      exact ⟨h, List.pairwise_singleton _ _, fun x hx' y hy => by
        rw [List.mem_singleton] at hy; subst hy; exact (hx x hx').symm⟩
    · exact h
theorem apart_pairwise (l : List (Finset (Party G))) : (apart l).Pairwise Disjoint :=
  foldl_apart_pairwise l [] List.Pairwise.nil

theorem foldl_apart_meets {l : List (Finset (Party G))} {e : Finset (Party G)} (he : e ∈ l) (hne : e.Nonempty) :
    ∀ o, ∃ d ∈ l.foldl apartStep o, ¬ Disjoint e d := by
  induction l with
  | nil => simp at he
  | cons a l ih =>
    intro o
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 he with rfl | he'
    · by_cases h : ∀ x ∈ o, Disjoint e x
      · refine ⟨e, mem_foldl_apart ?_, fun hd => hne.ne_empty (disjoint_self.1 hd)⟩
        simp [apartStep, if_pos h]
      · push Not at h
        obtain ⟨x, hx, hdx⟩ := h
        exact ⟨x, mem_foldl_apart (by unfold apartStep; split_ifs <;> simp [hx]), hdx⟩
    · exact ih he' _
theorem apart_meets {l : List (Finset (Party G))} {e : Finset (Party G)} (he : e ∈ l) (hne : e.Nonempty) :
    ∃ d ∈ apart l, ¬ Disjoint e d :=
  foldl_apart_meets he hne []

theorem foldl_apart_filter (l : List (Finset (Party G))) (q : Finset (Party G) → Bool) :
    ∀ o, (∀ d ∈ l.foldl apartStep o, q d) → (l.filter q).foldl apartStep o = l.foldl apartStep o := by
  induction l with
  | nil => intro o _; rfl
  | cons a l ih =>
    intro o h
    rw [List.foldl_cons] at h
    by_cases hq : q a
    · rw [List.filter_cons_of_pos hq, List.foldl_cons, List.foldl_cons]; exact ih _ h
    · rw [List.filter_cons_of_neg hq, List.foldl_cons]
      have hs : apartStep o a = o := by
        unfold apartStep
        split_ifs with hx
        · exact absurd (h a (mem_foldl_apart (by rw [apartStep, if_pos hx]; simp))) hq
        · rfl
      rw [hs] at h ⊢; exact ih o h
theorem apart_filter (l : List (Finset (Party G))) (q : Finset (Party G) → Bool) (h : ∀ d ∈ apart l, q d) :
    apart (l.filter q) = apart l :=
  foldl_apart_filter l q [] h
end MoulinMajority
