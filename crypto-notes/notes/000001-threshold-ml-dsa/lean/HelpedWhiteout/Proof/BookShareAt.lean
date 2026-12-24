import HelpedWhiteout.Proof.PlanBook
/-! # Time in a log: the number of events below an event, and chains sorted by age -/
namespace HelpedWhiteout.Book.Share
variable {α : Type}

/-- The event `e` stands in the log with `t` events below it. -/
def At (l : List α) (t : ℕ) (e : α) : Prop := l.reverse[t]? = some e

theorem at_cons {l : List α} {t : ℕ} {e x : α} : At (x :: l) t e ↔ At l t e ∨ (t = l.length ∧ e = x) := by
  unfold At
  rw [List.reverse_cons]
  rcases lt_trichotomy t l.length with h | h | h
  · rw [List.getElem?_append_left (by simpa using h)]
    constructor
    · exact Or.inl
    · rintro (h' | ⟨h', -⟩)
      · exact h'
      · omega
  · subst h
    rw [List.getElem?_append_right (by simp), List.getElem?_eq_none (l := l.reverse) (by simp)]
    simp [eq_comm]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    simp; omega
theorem At.lt {l : List α} {t : ℕ} {e : α} (h : At l t e) : t < l.length := by
  have := (List.getElem?_eq_some_iff.mp h).1
  simpa using this
theorem At.eq {l : List α} {t : ℕ} {e e' : α} (h : At l t e) (h' : At l t e') : e = e' :=
  Option.some.inj (h.symm.trans h')
theorem At.mem {l : List α} {t : ℕ} {e : α} (h : At l t e) : e ∈ l :=
  List.mem_reverse.mp (List.mem_of_getElem? h)
theorem at_of_mem {l : List α} {e : α} (h : e ∈ l) : ∃ t, At l t e :=
  List.getElem?_of_mem (List.mem_reverse.mpr h)
theorem At.cons {l : List α} {t : ℕ} {e : α} (h : At l t e) (x : α) : At (x :: l) t e := at_cons.mpr (.inl h)
theorem at_top (l : List α) (x : α) : At (x :: l) l.length x := at_cons.mpr (.inr ⟨rfl, rfl⟩)
theorem At.append {l : List α} {t : ℕ} {e : α} (h : At l t e) (u : List α) : At (u ++ l) t e := by
  induction u with
  | nil => exact h
  | cons x u ih => exact ih.cons x
theorem At.below {u l : List α} {t : ℕ} {e : α} (h : At (u ++ l) t e) : At l t e ∨ (l.length ≤ t ∧ e ∈ u) := by
  induction u with
  | nil => exact .inl h
  | cons x u ih =>
    have h : At (x :: (u ++ l)) t e := h
    rcases at_cons.mp h with h₁ | ⟨h₁, h₂⟩
    · exact (ih h₁).imp_right fun h => ⟨h.1, List.mem_cons_of_mem _ h.2⟩
    · exact .inr ⟨by rw [h₁, List.length_append]; omega, h₂ ▸ List.mem_cons_self⟩
theorem At.split {l : List α} {t : ℕ} {e : α} (h : At l t e) : ∃ l₁ l₂, l = l₁ ++ e :: l₂ ∧ l₂.length = t := by
  induction l with
  | nil => exact absurd h.lt (by simp)
  | cons x l ih =>
    rcases at_cons.mp h with h | ⟨h', h''⟩
    · obtain ⟨l₁, l₂, rfl, h₂⟩ := ih h
      exact ⟨x :: l₁, l₂, rfl, h₂⟩
    · exact ⟨[], l, by rw [h'']; rfl, h'.symm⟩
theorem at_above {u : List α} (l : List α) {e : α} (h : e ∈ u) : ∃ t, l.length ≤ t ∧ At (u ++ l) t e := by
  induction u with
  | nil => simp at h
  | cons x u ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(u ++ l).length, by simp, at_top _ _⟩
    · obtain ⟨t, h₁, h₂⟩ := ih h
      exact ⟨t, h₁, h₂.cons x⟩

/-- A finite set is a chain in the order of age, if each two members with no age between theirs are related. -/
theorem chain_of_age {S : Set α} (hS : S.Finite) (age : α → ℕ) (R : α → α → Prop)
    (h : ∀ b ∈ S, ∀ b' ∈ S, b ≠ b' → age b ≤ age b' → (∀ c ∈ S, age c ≤ age b ∨ age b' ≤ age c) → R b b') :
    ∃ bs : List α, (∀ b ∈ S, b ∈ bs) ∧ bs.IsChain R := by
  let bs := hS.toFinset.toList.mergeSort fun a b => decide (age a ≤ age b)
  have hp : bs.Perm hS.toFinset.toList := List.mergeSort_perm _ _
  have hm : ∀ b, b ∈ bs ↔ b ∈ S := fun b => by rw [hp.mem_iff]; simp
  have hn : bs.Nodup := hp.nodup_iff.mpr (Finset.nodup_toList _)
  have hs : bs.Pairwise fun a b => age a ≤ age b := by
    have := List.pairwise_mergeSort (le := fun a b => decide (age a ≤ age b))
      (fun a b c h₁ h₂ => by simp at *; omega) (fun a b => by simp; omega) hS.toFinset.toList
    exact this.imp fun h => by simpa using h
  have hle : ∀ i j (hi : i < bs.length) (hj : j < bs.length), i ≤ j → age bs[i] ≤ age bs[j] := fun i j hi hj hij => by
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hs i j hi hj hij
  refine ⟨bs, fun b hb => (hm b).mpr hb, List.isChain_iff_getElem.mpr fun i hi => ?_⟩
  refine h _ ((hm _).mp (List.getElem_mem _)) _ ((hm _).mp (List.getElem_mem _)) ?_ (hle _ _ _ _ (by omega)) fun c hc => ?_
  · intro e
    have := (hn.getElem_inj_iff).mp e
    omega
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((hm c).mpr hc)
    by_cases hki : k ≤ i
    · exact .inl (hle _ _ _ _ hki)
    · exact .inr (hle _ _ _ _ (by omega))
end HelpedWhiteout.Book.Share
