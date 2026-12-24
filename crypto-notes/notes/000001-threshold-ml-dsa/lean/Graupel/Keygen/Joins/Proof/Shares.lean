import Graupel.Keygen.Joins.Statement.Ideal
/-! # The T least honest parties, and the key of a record -/
noncomputable section
namespace Graupel.Keygen.Joins
open Classical Finset Function Common Whole
variable {T N : ℕ} {C : Finset Party} {D : Type}

theorem least_sub : least T N C ⊆ honest N C := filter_subset ..
theorem card_least (h : T ≤ #(honest N C)) : #(least T N C) = T := by
  refine le_antisymm ?_ ?_
  · refine (card_le_card_of_injOn (fun j => #{k ∈ honest N C | k < j}) (fun j m => mem_coe.2 (mem_range.2 (mem_filter.1 m).2))
      fun i hi j hj e => ?_).trans_eq (card_range T)
    have grow {a b : Party} (m : a ∈ honest N C) (l : a < b) : #{k ∈ honest N C | k < a} < #{k ∈ honest N C | k < b} :=
      card_lt_card ⟨fun k u => mem_filter.2 ⟨(mem_filter.1 u).1, (mem_filter.1 u).2.trans l⟩,
        fun u => lt_irrefl a (mem_filter.1 (u (mem_filter.2 ⟨m, l⟩))).2⟩
    rcases lt_trichotomy i j with l | l | l
    exacts [absurd e (grow (least_sub hi) l).ne, l, absurd e (grow (least_sub hj) l).ne']
  rcases (honest N C \ least T N C).eq_empty_or_nonempty with e | e
  · exact h.trans (card_le_card (sdiff_eq_empty_iff_subset.1 e))
  obtain ⟨a, b⟩ := mem_sdiff.1 (min'_mem _ e)
  refine (not_lt.1 fun l => b (mem_filter.2 ⟨a, l⟩)).trans (card_le_card fun k hk => ?_)
  by_contra n
  exact absurd (min'_le _ k (mem_sdiff.2 ⟨(mem_filter.1 hk).1, n⟩)) (not_le.2 (mem_filter.1 hk).2)
/-- The test on all sets gives the test on the record. -/
theorem Ideal.Stage.Passes.key {κ : Keys} {d : Naming D} {S : Finset Party} (h : (Ideal.Stage.storing κ d S).Passes T N C) :
    ∀ x ∈ (d.formed N C κ).key T N C, x = ringElement κ.ok := fun x m => by
  unfold Formed.key at m
  dsimp only at m
  split_ifs at m with c
  swap; · cases m
  refine (Option.some.inj m).symm.trans (Eq.trans (sum_congr rfl fun j u => ?_) (h.2.2 _ least_sub (card_least c.1)))
  rw [Naming.formed, if_pos (least_sub u), Option.getD_some]
end Graupel.Keygen.Joins
