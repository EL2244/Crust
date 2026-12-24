import LowerBounds.Signer.Proof.Helpers
/-! # Witnesses for the tie among helpers

At 25 parties the 24 helpers leave a tie between any two values. One more helper ends it, and so does a check that fixes
the shared value. -/
namespace LowerBounds.Signer.Helpers.Witness
open Finset Polynomial

instance : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩

/-- The place of helper `i`. -/
def place (i : Fin 24) : ZMod 8380417 := (i.val + 1 : ℕ)

/-- With 24 helpers of which 8 are corrupt, one list of answers fits the shared values 0 and 1 modulo 8380417, with
different points for the 25th party. Each rule on these answers is right with chance at most 1/2 in one of the cases. -/
theorem at_25 : ∃ (a : Fin 24 → ZMod 8380417) (K : Finset (Fin 24)) (u : (ZMod 8380417)[X]) (K' : Finset (Fin 24))
    (u' : (ZMod 8380417)[X]), Explains 8 place a K u ∧ Explains 8 place a K' u' ∧ u.eval 0 = 0 ∧ u'.eval 0 = 1 ∧
      u.eval 25 ≠ u'.eval 25 ∧ ∀ rule : (Fin 24 → ZMod 8380417) → PMF (ZMod 8380417),
        rule a (u.eval 25) ≤ 1 / 2 ∨ rule a (u'.eval 25) ≤ 1 / 2 :=
  Proof.noRule _ (Fin 24) 8 place 25 0 1 zero_ne_one (by simp) (by decide +kernel) (by decide +kernel)

/-- Control: with `3f + 1` helpers at distinct places, the answers fix the polynomial. -/
theorem one_more {F P : Type} [Field F] [Fintype P] [DecidableEq P] {f : ℕ} {x : P → F} (hx : Function.Injective x)
    (hN : 3 * f + 1 ≤ Fintype.card P) {a : P → F} {K K' : Finset P} {u u' : F[X]} (h : Explains f x a K u)
    (h' : Explains f x a K' u') : u = u' := by
  classical
  refine eq_of_natDegree_lt_card_of_eval_eq' u u' ((K ∪ K')ᶜ.image x) (fun y hy => ?_) ?_
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    simp only [mem_compl, mem_union, not_or] at hi
    rw [← h.2.2 i hi.1, ← h'.2.2 i hi.2]
  · have := card_union_le K K'
    have := h.1
    have := h'.1
    rw [card_image_of_injective _ hx, card_compl]
    exact (max_le h.2.1 h'.2.1).trans_lt (by omega)

/-- Control: if a public check fixes the shared value, the answers of `3f` helpers fix the polynomial. -/
theorem value_fixed {F P : Type} [Field F] [Fintype P] [DecidableEq P] {f : ℕ} {x : P → F} (hx : Function.Injective x)
    (h0 : ∀ i, x i ≠ 0) (hN : 3 * f ≤ Fintype.card P) {a : P → F} {K K' : Finset P} {u u' : F[X]}
    (h : Explains f x a K u) (h' : Explains f x a K' u') (hv : u.eval 0 = u'.eval 0) : u = u' := by
  classical
  refine eq_of_natDegree_lt_card_of_eval_eq' u u' (insert 0 ((K ∪ K')ᶜ.image x)) (fun y hy => ?_) ?_
  · rcases mem_insert.1 hy with rfl | hy
    · exact hv
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
      simp only [mem_compl, mem_union, not_or] at hi
      rw [← h.2.2 i hi.1, ← h'.2.2 i hi.2]
  · have := card_union_le K K'
    have := h.1
    have := h'.1
    rw [card_insert_of_notMem (by simp [h0]), card_image_of_injective _ hx, card_compl]
    exact (max_le h.2.1 h'.2.1).trans_lt (by omega)

end LowerBounds.Signer.Helpers.Witness
