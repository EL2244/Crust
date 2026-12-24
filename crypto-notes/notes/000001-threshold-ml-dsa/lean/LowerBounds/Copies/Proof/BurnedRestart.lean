import LowerBounds.Copies.Statement.Burned
/-! # Faked restarts strand any number of blocks -/
noncomputable section
namespace LowerBounds.Copies.Burned
open Classical Finset
variable {N : ℕ} {E : Dealer N}

/-- The blocks with a round out. -/
def deals (E : Dealer N) (s : List (Finset (Fin N) × Finset (Fin N))) : Finset ℕ := ((owed E s).map Prod.fst).toFinset

theorem mem_deals {s t} : t ∈ deals E s ↔ ∃ r ∈ owed E s, r.1 = t := by simp only [deals, List.mem_toFinset, List.mem_map]

theorem deals_mono (m s) : deals E s ⊆ deals E (m :: s) := fun _ ht => by
  obtain ⟨r, hr, rfl⟩ := mem_deals.1 ht
  exact mem_deals.2 ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨r, hr, rfl⟩), rfl⟩

theorem deals_le (hE : ∀ s, ∀ r ∈ E s, r.1 ≤ s.length) (s) : ∀ r ∈ owed E s, r.1 ≤ s.length := by
  induction s with
  | nil => exact hE []
  | cons m s ih =>
    intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact hE _ r hr
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
      exact (ih q hq).trans (Nat.le_succ _)

theorem stranded : Stranded := fun N ℓ f E H x hN hH hx hE hP k => by
  have new : ∀ s, ∀ r ∈ E s, (r.2 ∩ insert x H).Nonempty := fun s r hr => by
    have h1 := (hE s r hr).2
    have h2 := card_union_add_card_inter r.2 (insert x H)
    have h3 := card_le_univ (r.2 ∪ insert x H)
    rw [card_insert_of_notMem hx, Fintype.card_fin] at *
    exact card_pos.1 (by omega)
  -- one step keeps each round waiting, if x is gone for all blocks that are out
  have keep : ∀ R s, (∀ r ∈ owed E s, (r.2 ∩ insert x H).Nonempty ∧ x ∈ gone r.1 ((H, R) :: s)) →
      ∀ r ∈ owed E ((H, R) :: s), (r.2 ∩ insert x H).Nonempty := fun R s hs r hr => by
    rcases List.mem_append.1 hr with hr | hr
    · exact new _ r hr
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
      obtain ⟨⟨y, hy⟩, g⟩ := hs q hq
      refine ⟨y, mem_inter.2 ⟨mem_inter.2 ⟨(mem_inter.1 hy).1, ?_⟩, (mem_inter.1 hy).2⟩⟩
      rcases mem_insert.1 (mem_inter.1 hy).2 with rfl | h
      · exact mem_union_right _ g
      · exact mem_union_left _ h
  suffices main : ∃ s, (∀ r ∈ owed E s, (r.2 ∩ insert x H).Nonempty) ∧ (∀ m ∈ s, m.1 = H ∧ m.2 ⊆ {x}) ∧ k ≤ #(deals E s) by
    obtain ⟨s, h1, h2, h3⟩ := main
    exact ⟨s, fun r hr e => by simpa [e] using h1 r hr, h2, h3⟩
  induction k with
  | zero => exact ⟨[], new [], by simp, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨s, h1, h2, h3⟩ := ih
    by_contra none
    have le := deals_le fun s r hr => (hE s r hr).1
    have legal : ∀ n, ∀ m ∈ List.replicate n (H, (∅ : Finset (Fin N))) ++ (H, {x}) :: s, m.1 = H ∧ m.2 ⊆ {x} :=
      fun n m hm => by
        rcases List.mem_append.1 hm with hm | hm
        · rw [List.eq_of_mem_replicate hm]; simp
        · rcases List.mem_cons.1 hm with rfl | hm
          · simp
          · exact h2 m hm
    have away : ∀ n, ∀ t ≤ s.length, x ∈ gone t (List.replicate n (H, ∅) ++ (H, {x}) :: s) := fun n t ht => by
      induction n with
      | zero => simp [gone, ht]
      | succ n ih =>
        rw [List.replicate_succ, List.cons_append, gone, if_pos (by simp; omega)]
        exact mem_union_right _ ih
    -- a waiting history that holds the old blocks holds no new one
    have old : ∀ n, (∀ r ∈ owed E (List.replicate n (H, ∅) ++ (H, {x}) :: s), (r.2 ∩ insert x H).Nonempty) →
        deals E s ⊆ deals E (List.replicate n (H, ∅) ++ (H, {x}) :: s) →
        ∀ r ∈ owed E (List.replicate n (H, ∅) ++ (H, {x}) :: s), r.1 ≤ s.length := fun n w sub r hr => by
      by_contra late
      refine none ⟨_, w, legal n, h3.trans_lt (card_lt_card ⟨sub, fun back => late ?_⟩)⟩
      obtain ⟨q, hq, e⟩ := mem_deals.1 (back (mem_deals.2 ⟨r, hr, rfl⟩))
      exact e ▸ le s q hq
    have wait : ∀ n, (∀ r ∈ owed E (List.replicate n (H, ∅) ++ (H, {x}) :: s), (r.2 ∩ insert x H).Nonempty) ∧
        deals E s ⊆ deals E (List.replicate n (H, ∅) ++ (H, {x}) :: s) := fun n => by
      induction n with
      | zero => exact ⟨keep _ _ fun r hr => ⟨h1 r hr, away 0 _ (le s r hr)⟩, deals_mono _ _⟩
      | succ n ih =>
        exact ⟨keep _ _ fun r hr => ⟨ih.1 r hr, away (n + 1) _ (old n ih.1 ih.2 r hr)⟩, ih.2.trans (deals_mono _ _)⟩
    obtain ⟨n, r, hr, e⟩ := hP _ (legal 0)
    simpa [e] using (wait n).1 r hr
end LowerBounds.Copies.Burned
