import Gyre.Async.Statement.Sumcheck.Chain

set_option linter.unusedSectionVars false

namespace Gyre.Async.Luck.Deal

open Gyre.Async.Whole.Chain

open scoped Classical

variable {K A : Type} [Field K] [Fintype K] [DecidableEq K] [CommRing A] [Algebra K A]

variable (h : A) (m : ℕ) (x y : ℕ → A) (S0 : A) (μ : ℕ → A)

theorem sumAfter_point {q q' : Fin m → A} : ∀ j, (∀ b : Fin m, b.1 < j → q b = q' b) →
    sumAfter h m q S0 μ j = sumAfter h m q' S0 μ j
  | 0, _ => rfl
  | j + 1, hq => by
    simp only [sumAfter]
    split_ifs with hj
    · rw [sumAfter_point j fun b hb => hq b (by omega), hq ⟨j, hj⟩ (by simp)]
    · rfl

theorem sumAfter_values {q : Fin m → A} {μ μ' : ℕ → A} : ∀ j, (∀ n < 2 * j, μ n = μ' n) →
    sumAfter h m q S0 μ j = sumAfter h m q S0 μ' j
  | 0, _ => rfl
  | j + 1, hμ => by
    simp only [sumAfter]
    split_ifs with hj
    · rw [sumAfter_values j fun n hn => hμ n (by omega), hμ (2 * j) (by omega), hμ (2 * j + 1) (by omega)]
    · rfl

variable {h m x y S0 μ}

theorem card_mono {β : Type} [Fintype β] {p q : β → Prop} {dp : DecidablePred p} {dq : DecidablePred q}
    (h : ∀ z, p z → q z) : (@Finset.filter β p dp Finset.univ).card ≤ (@Finset.filter β q dq Finset.univ).card :=
  Finset.card_le_card fun z hz => (@Finset.mem_filter β q dq _ z).2
    ⟨Finset.mem_univ _, h z ((@Finset.mem_filter β p dp _ z).1 hz).2⟩

theorem card_list {α β : Type} [Fintype β] (T : List α) (E : α → β → Prop) [∀ τ, DecidablePred (E τ)]
    {d : DecidablePred fun z => ∃ τ ∈ T, E τ z} {N b : ℕ} (hb : ∀ τ ∈ T, (Finset.univ.filter (E τ)).card * N ≤ b) :
    (Finset.univ.filter fun z => ∃ τ ∈ T, E τ z).card * N ≤ T.length * b := by
  induction T with
  | nil => simp
  | cons τ T ih =>
    have hsub : (Finset.univ.filter fun z => ∃ τ' ∈ τ :: T, E τ' z) ⊆
        Finset.univ.filter (E τ) ∪ Finset.univ.filter fun z => ∃ τ' ∈ T, E τ' z := by
      intro z hz
      obtain ⟨τ', h1, h3⟩ := (Finset.mem_filter.1 hz).2
      rcases List.mem_cons.1 h1 with rfl | h1
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, τ', h1, h3⟩)
    have h1 := hb τ List.mem_cons_self
    have h3 := ih (d := inferInstance) fun τ' h => hb τ' (List.mem_cons_of_mem _ h)
    have h4 := Nat.mul_le_mul_right N ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
    rw [add_mul] at h4
    rw [List.length_cons, add_mul, one_mul]
    omega

end Gyre.Async.Luck.Deal
