import Seed.OwnKeys.Statement.Late
namespace Seed.OwnKeys.Late
open Classical Finset
variable {N T f : ℕ} {honest : Finset (Fin N)}

theorem mem_voters {log : List (Vote N)} {P : Vote N → Prop} {u : ℕ} {j : Fin N} :
    j ∈ voters log P u ↔ ∃ v ∈ log, v.party = j ∧ P v ∧ v.view = u := by
  simp only [voters, mem_filter, mem_univ, true_and]
theorem voters_mono (v : Vote N) (log : List (Vote N)) (P : Vote N → Prop) (u : ℕ) :
    voters log P u ⊆ voters (v :: log) P u :=
  fun _ hj => by
    obtain ⟨w, hw, h⟩ := (mem_filter.1 hj).2
    exact mem_filter.2 ⟨mem_univ _, w, List.mem_cons_of_mem _ hw, h⟩
theorem Certified.cons {log : List (Vote N)} {u : ℕ} (h : Certified T log u) (v : Vote N) : Certified T (v :: log) u :=
  h.imp fun _ h => h.imp fun _ h => h.trans (card_le_card (voters_mono _ _ _ _))
theorem card_honest (hf : #honestᶜ ≤ f) (A : Finset (Fin N)) : #A - f ≤ #(honest ∩ A) := by
  have : A ⊆ honest ∩ A ∪ honestᶜ := fun j hj => by by_cases h : j ∈ honest <;> simp [h, hj]
  have := (card_le_card this).trans (card_union_le _ _)
  omega

/-- An honest vote of view u + 1, or a certificate of it, comes after a certificate of u. -/
theorem before (hf : #honestᶜ ≤ f) (hT : f < T) (u : ℕ) : ∀ log : List (Vote N), Ruled T honest log →
    ((∃ w ∈ log, w.party ∈ honest ∧ w.view = u + 1) ∨ Certified T log (u + 1)) → Certified T log u
  | [], _, h => by
    rcases h with ⟨w, hw, _⟩ | ⟨c, b, hc⟩
    · cases hw
    · simp [voters] at hc; omega
  | v :: log, hr, h => by
    have ih := before hf hT u log hr.1
    have key : ∃ w ∈ v :: log, w.party ∈ honest ∧ w.view = u + 1 := by
      rcases h with h | ⟨c, b, hc⟩
      · exact h
      · have := card_honest hf (voters (v :: log) (Vote.For c b) (u + 1))
        obtain ⟨j, hj⟩ := card_pos.1 (by omega : 0 < #(honest ∩ voters (v :: log) (Vote.For c b) (u + 1)))
        obtain ⟨w, hw, rfl, _, h3⟩ := mem_voters.1 (mem_inter.1 hj).2
        exact ⟨w, hw, (mem_inter.1 hj).1, h3⟩
    obtain ⟨w, hw, hh, hv⟩ := key
    rcases List.mem_cons.1 hw with rfl | hw
    · have := hr.2 hh
      refine Certified.cons ?_ _
      cases hk : w.kind <;> simp only [hk, hv] at this
      · rcases this with h | h | h; exacts [by omega, h, ih (.inr h)]
      · rcases this with h | h | h; exacts [by omega, h, ih (.inr h)]
      · exact ih (.inr this)
    · exact (ih (.inl ⟨w, hw, hh, hv⟩)).cons _

theorem certified_of_carries {v : Vote N} {log : List (Vote N)} {u : ℕ} (hf : #honestᶜ ≤ f) (hT : f < T)
    (hr : Ruled T honest (v :: log)) (hh : v.party ∈ honest) (hc : v.Carries u) : Certified T log u := by
    have := hr.2 hh
    unfold Vote.Carries at hc
    cases hk : v.kind <;> simp only [hk] at this hc <;> rw [hc] at this
    · rcases this with h | h | h; exacts [by omega, h, before hf hT u log hr.1 (.inr h)]
    · rcases this with h | h | h; exacts [by omega, h, before hf hT u log hr.1 (.inr h)]
    · exact this

theorem order : Order := by
  intro N T f honest v log u hf hT hr hh hc
  obtain ⟨c, b, hc⟩ := certified_of_carries hf hT hr hh hc
  have h1 : voters log (Vote.For c b) u ⊆ voters log (fun _ => True) u := fun j hj => by
    obtain ⟨w, hw, h1, _, h3⟩ := mem_voters.1 hj
    exact mem_voters.2 ⟨w, hw, h1, trivial, h3⟩
  have := card_honest hf (voters log (fun _ => True) u)
  have := card_le_card h1
  omega

theorem shut : Shut := by
  intro N T f honest log u hf hT hr hlt
  have key : ∀ v ∈ log, v.party ∈ honest → ¬ v.Carries u := by
    induction log with
    | nil => simp
    | cons w log ih =>
      intro v hv hh hc
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hlt ((certified_of_carries hf hT hr hh hc).cons _)
      · exact ih hr.1 (fun h => hlt (h.cons _)) v hv hh hc
  refine Nat.lt_succ_of_le (le_trans (card_le_card fun j hj => ?_) hf)
  rcases mem_union.1 hj with h | h
  · exact h
  · obtain ⟨v, hv, rfl, hc⟩ := (mem_filter.1 h).2
    exact mem_compl.2 fun hh => key v hv hh hc

theorem count : Count := by
  intro N f A B hA hB
  have h1 := card_union_add_card_inter A B
  have h2 := card_le_univ (A ∪ B)
  rw [Fintype.card_fin] at h2
  have h3 := card_le_univ A
  rw [Fintype.card_fin] at h3
  omega
end Seed.OwnKeys.Late
