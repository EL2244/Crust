import MoulinMajority.Proof.Selection.List
noncomputable section
namespace MoulinMajority.Bound
open Classical Finset
variable {G : Setup}

theorem path_mem {l : List (Finset (Party G))} {i : Party G} : i ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ e ∈ l, i ∈ e := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem path_disj {o : List (Finset (Party G))} {e : Finset (Party G)} :
    (∀ d ∈ o, Disjoint e d) ↔ Disjoint e (o.foldr (· ∪ ·) ∅) := by
  constructor
  · intro h; rw [disjoint_right]; intro i hi hie
    obtain ⟨d, hd, hid⟩ := path_mem.1 hi
    exact disjoint_left.1 (h d hd) hie hid
  · intro h d hd; rw [disjoint_left]; intro i hie hid
    exact disjoint_left.1 h hie (path_mem.2 ⟨d, hd, hid⟩)
theorem path_snoc (o : List (Finset (Party G))) (e : Finset (Party G)) :
    (o ++ [e]).foldr (· ∪ ·) ∅ = o.foldr (· ∪ ·) ∅ ∪ e := by
  ext i; simp only [path_mem, mem_union, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨d, hd | rfl, hid⟩
    · exact Or.inl ⟨d, hd, hid⟩
    · exact Or.inr hid
  · rintro (⟨d, hd, hid⟩ | h)
    · exact ⟨d, Or.inl hd, hid⟩
    · exact ⟨e, Or.inr rfl, h⟩

def PathTyp (C1 C2 : Finset (Party G)) (n1 n2 : ℕ) : Prop :=
  (C1 = C2 ∧ (n1 = n2 ∨ n1 = n2 + 1)) ∨ (∃ y, y ∉ C1 ∧ C2 = insert y C1 ∧ n1 = n2) ∨
    (∃ w, w ∉ C2 ∧ C1 = insert w C2 ∧ n1 = n2 + 1)

theorem path_erase {e : Finset (Party G)} {y : Party G} (he : #e ≤ 2) (hy : y ∈ e) :
    e = {y} ∨ ∃ w, w ≠ y ∧ e = {y, w} := by
  haveI : Nonempty (Party G) := ⟨y⟩
  have h1 : #(e.erase y) ≤ 1 := by rw [card_erase_of_mem hy]; omega
  obtain ⟨w, hw⟩ := card_le_one_iff_subset_singleton.1 h1
  by_cases hw' : w ∈ e.erase y
  · right; refine ⟨w, (mem_erase.1 hw').1, ?_⟩
    ext i; constructor
    · intro hi; by_cases hiy : i = y
      · simp [hiy]
      · have := hw (mem_erase.2 ⟨hiy, hi⟩); simp at this; simp [this]
    · intro hi; simp at hi; rcases hi with rfl | rfl
      · exact hy
      · exact (mem_erase.1 hw').2
  · left; ext i; constructor
    · intro hi; by_contra hiy; simp at hiy
      have := hw (mem_erase.2 ⟨hiy, hi⟩); simp at this; subst this; exact hw' (mem_erase.2 ⟨hiy, hi⟩)
    · intro hi; simp at hi; subst hi; exact hy

theorem path_step {C1 C2 : Finset (Party G)} {n1 n2 : ℕ} (h : PathTyp C1 C2 n1 n2) (e : Finset (Party G)) (he : #e ≤ 2) :
    PathTyp (if Disjoint e C1 then C1 ∪ e else C1) (if Disjoint e C2 then C2 ∪ e else C2)
      (if Disjoint e C1 then n1 + 1 else n1) (if Disjoint e C2 then n2 + 1 else n2) := by
  by_cases d1 : Disjoint e C1 <;> by_cases d2 : Disjoint e C2 <;> simp only [d1, d2, if_true, if_false]
  · rcases h with ⟨rfl, hn⟩ | ⟨y, hy, rfl, rfl⟩ | ⟨w, hw, rfl, rfl⟩
    · exact Or.inl ⟨rfl, by omega⟩
    · have hye : y ∉ e := fun h' => disjoint_left.1 d2 h' (mem_insert_self _ _)
      exact Or.inr (Or.inl ⟨y, fun h' => (mem_union.1 h').elim hy hye, by rw [insert_union], rfl⟩)
    · have hwe : w ∉ e := fun h' => disjoint_left.1 d1 h' (mem_insert_self _ _)
      exact Or.inr (Or.inr ⟨w, fun h' => (mem_union.1 h').elim hw hwe, by rw [insert_union], rfl⟩)
  · rcases h with ⟨rfl, hn⟩ | ⟨y, hy, rfl, rfl⟩ | ⟨w, hw, rfl, rfl⟩
    · exact absurd d1 d2
    · have hye : y ∈ e := by
        by_contra hye; apply d2; rw [disjoint_insert_right]; exact ⟨hye, d1⟩
      rcases path_erase he hye with rfl | ⟨w, hwy, rfl⟩
      · exact Or.inl ⟨by ext i; simp only [mem_union, mem_insert, mem_singleton]; tauto, Or.inr rfl⟩
      · have hw1 : w ∉ C1 := fun h' => disjoint_left.1 d1 (by simp) h'
        refine Or.inr (Or.inr ⟨w, by simp [hwy, hw1], by ext i; simp only [mem_union, mem_insert, mem_singleton]; tauto, rfl⟩)
    · exact absurd (disjoint_of_subset_right (subset_insert _ _) d1) d2
  · rcases h with ⟨rfl, hn⟩ | ⟨y, hy, rfl, rfl⟩ | ⟨w, hw, rfl, rfl⟩
    · exact absurd d2 d1
    · exact absurd (disjoint_of_subset_right (subset_insert _ _) d2) d1
    · have hwe : w ∈ e := by
        by_contra hwe; apply d1; rw [disjoint_insert_right]; exact ⟨hwe, d2⟩
      rcases path_erase he hwe with rfl | ⟨z, hzw, rfl⟩
      · exact Or.inl ⟨by ext i; simp only [mem_union, mem_insert, mem_singleton]; tauto, Or.inl rfl⟩
      · have hz2 : z ∉ C2 := fun h' => disjoint_left.1 d2 (by simp) h'
        refine Or.inr (Or.inl ⟨z, by simp [hzw, hz2], by ext i; simp only [mem_union, mem_insert, mem_singleton]; tauto, rfl⟩)
  · exact h

theorem path_ends_step (o : List (Finset (Party G))) (e : Finset (Party G)) :
    (if Disjoint e (o.foldr (· ∪ ·) ∅) then o.foldr (· ∪ ·) ∅ ∪ e else o.foldr (· ∪ ·) ∅) =
      (apartStep o e).foldr (· ∪ ·) ∅ ∧
    (if Disjoint e (o.foldr (· ∪ ·) ∅) then o.length + 1 else o.length) = (apartStep o e).length := by
  by_cases hd : Disjoint e (o.foldr (· ∪ ·) ∅)
  · have h' : ∀ x ∈ o, Disjoint e x := path_disj.2 hd
    rw [if_pos hd, if_pos hd]; unfold apartStep; rw [if_pos h', path_snoc]; simp
  · have h' : ¬ ∀ x ∈ o, Disjoint e x := fun h'' => hd (path_disj.1 h'')
    rw [if_neg hd, if_neg hd]; unfold apartStep; rw [if_neg h']; simp

theorem path_one (l : List (Finset (Party G))) (x : Party G) (h2 : ∀ e ∈ l, #e ≤ 2) :
    (apart l).length ≤ (apart (l.filter fun e => x ∉ e)).length + 1 := by
  have key : ∀ (l o1 o2 : List (Finset (Party G))), (∀ e ∈ l, #e ≤ 2) →
      PathTyp (o1.foldr (· ∪ ·) ∅) (insert x (o2.foldr (· ∪ ·) ∅)) o1.length o2.length →
      (l.foldl apartStep o1).length ≤ ((l.filter fun e => x ∉ e).foldl apartStep o2).length + 1 := by
    intro l
    induction l with
    | nil =>
      intro o1 o2 _ h
      simp only [List.foldl_nil, List.filter_nil]
      rcases h with ⟨-, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> omega
    | cons e l ih =>
      intro o1 o2 hl h
      have he := hl e List.mem_cons_self
      have hs := path_step h e he
      have hl' : ∀ e' ∈ l, #e' ≤ 2 := fun e' he' => hl e' (List.mem_cons_of_mem _ he')
      obtain ⟨e1, l1⟩ := path_ends_step o1 e
      rw [e1, l1] at hs
      simp only [List.foldl_cons]
      by_cases hx : x ∈ e
      · rw [List.filter_cons_of_neg (by simpa using hx)]
        have hnd : ¬ Disjoint e (insert x (o2.foldr (· ∪ ·) ∅)) := fun h' =>
          disjoint_left.1 h' hx (mem_insert_self _ _)
        simp only [hnd, if_false] at hs
        exact ih _ _ hl' hs
      · rw [List.filter_cons_of_pos (by simpa using hx), List.foldl_cons]
        obtain ⟨e2, l2⟩ := path_ends_step o2 e
        have hd2 : Disjoint e (insert x (o2.foldr (· ∪ ·) ∅)) ↔ Disjoint e (o2.foldr (· ∪ ·) ∅) := by
          rw [disjoint_insert_right]; simp [hx]
        have e2' : (if Disjoint e (insert x (o2.foldr (· ∪ ·) ∅)) then insert x (o2.foldr (· ∪ ·) ∅) ∪ e
            else insert x (o2.foldr (· ∪ ·) ∅)) = insert x ((apartStep o2 e).foldr (· ∪ ·) ∅) := by
          rw [← e2]; by_cases hd : Disjoint e (o2.foldr (· ∪ ·) ∅)
          · rw [if_pos (hd2.2 hd), if_pos hd, insert_union]
          · rw [if_neg (fun h' => hd (hd2.1 h')), if_neg hd]
        have l2' : (if Disjoint e (insert x (o2.foldr (· ∪ ·) ∅)) then o2.length + 1 else o2.length) =
            (apartStep o2 e).length := by
          rw [← l2]; by_cases hd : Disjoint e (o2.foldr (· ∪ ·) ∅)
          · rw [if_pos (hd2.2 hd), if_pos hd]
          · rw [if_neg (fun h' => hd (hd2.1 h')), if_neg hd]
        rw [e2', l2'] at hs
        exact ih _ _ hl' hs
  exact key l [] [] h2 (Or.inr (Or.inl ⟨x, by simp, by simp, rfl⟩))

theorem among_insert_eq (l : List (Finset (Party G))) (A : Finset (Party G)) (a : Party G) :
    among l (insert a A) = (among l A).filter fun e => a ∉ e := by
  rw [insert_eq, union_comm, ← among_among]
  unfold among
  exact List.filter_congr fun e _ => by simp [disjoint_singleton_right]

theorem count_mono (P Nw : List (Finset (Party G))) (M D : Finset (Party G)) (h2 : ∀ e ∈ P, #e ≤ 2) :
    #M + (apart (among P M)).length ≤ #(M ∪ D) + (apart (among (P ++ Nw) (M ∪ D))).length := by
  have hD : ∀ D : Finset (Party G), (apart (among P M)).length ≤ (apart (among P (M ∪ D))).length + #(D \ M) := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | @insert a D' ha ih =>
      by_cases haM : a ∈ M
      · have h1 : M ∪ insert a D' = M ∪ D' := by rw [union_insert, insert_eq_of_mem (mem_union_left _ haM)]
        have h3 : insert a D' \ M = D' \ M := insert_sdiff_of_mem _ haM
        rw [h1, h3]; exact ih
      · have h1 : M ∪ insert a D' = insert a (M ∪ D') := by rw [union_insert]
        have h3 : #(insert a D' \ M) = #(D' \ M) + 1 := by
          rw [insert_sdiff_of_notMem _ haM, card_insert_of_notMem (fun h => ha (mem_sdiff.1 h).1)]
        rw [h1, among_insert_eq, h3]
        have := path_one (among P (M ∪ D')) a fun e he => h2 e ((among_sublist _ _).subset he)
        omega
  have h1 := hD D
  have h3 : #(M ∪ D) = #M + #(D \ M) := by
    rw [← card_union_of_disjoint (disjoint_sdiff : Disjoint M (D \ M)), union_sdiff_self_eq_union]
  have h4 : (apart (among P (M ∪ D))).length ≤ (apart (among (P ++ Nw) (M ∪ D))).length := by
    have e1 : among (P ++ Nw) (M ∪ D) = among P (M ∪ D) ++ among Nw (M ∪ D) := by unfold among; rw [List.filter_append]
    have e2 : apart (among P (M ∪ D) ++ among Nw (M ∪ D)) = (among Nw (M ∪ D)).foldl apartStep (apart (among P (M ∪ D))) := by
      rw [apart_eq, List.foldl_append]; rfl
    obtain ⟨r, hr, -⟩ := foldl_apart_prefix (among Nw (M ∪ D)) (apart (among P (M ∪ D)))
    rw [e1, e2, hr, List.length_append]; omega
  omega
end MoulinMajority.Bound
