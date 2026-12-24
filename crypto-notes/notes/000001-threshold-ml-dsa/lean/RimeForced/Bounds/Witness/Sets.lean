import RimeForced.Bounds.Proof.Sets
/-! # One signer set for each cheater: witnesses and controls -/
noncomputable section
namespace RimeForced.Bounds.Witness
open Classical Finset

/-- The count is met: at 17 of 25 a rule that avoids the parties that have shown loses at most one set for each of up to eight
cheaters. -/
theorem avoiding_meets : ∃ rule : List (Fin 25) → Finset (Fin 25), (∀ shown, #(rule shown) = 17) ∧
    ∀ C shown, #C ≤ 8 → Fails rule C shown → shown.length ≤ #C := by
  have ex (l : List (Fin 25)) : ∃ S : Finset (Fin 25), #S = 17 ∧ (#l.toFinset ≤ 8 → Disjoint S l.toFinset) := by
    by_cases h : #l.toFinset ≤ 8
    · obtain ⟨S, hS, c⟩ := exists_subset_card_eq (s := univ \ l.toFinset) (n := 17) (by simp [card_sdiff]; omega)
      exact ⟨S, c, fun _ => (subset_sdiff.1 hS).2⟩
    · obtain ⟨S, -, c⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 25))) (n := 17) (by simp)
      exact ⟨S, c, fun n => (h n).elim⟩
  choose rule card avoid using ex
  refine ⟨rule, card, fun C l hC h => ?_⟩
  have key : ∀ l, Fails rule C l → l.Nodup ∧ l.toFinset ⊆ C := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      rintro ⟨a, b, c⟩
      obtain ⟨n, s⟩ := ih c
      exact ⟨List.nodup_cons.2 ⟨fun m => disjoint_left.1 (avoid l ((card_le_card s).trans hC)) b (List.mem_toFinset.2 m), n⟩,
        by simp [insert_subset_iff, a, s]⟩
  rw [← List.toFinset_card_of_nodup (key l h).1]
  exact card_le_card (key l h).2

/-- Control: the claim does not extend to all rules with coins. Cheaters can always show a member of a set that they spoil, and at 17 of 25 no
eight cheaters make eight sets fail in the mean against uniform draws. -/
theorem uniform_escapes (C : Finset (Fin 25)) (hC : #C = 8) :
    (∃ shows : List (Fin 25) → Finset (Fin 25) → Fin 25, ∀ shown S, ¬ Disjoint S C → shows shown S ∈ S ∩ C) ∧
    ∀ shows : List (Fin 25) → Finset (Fin 25) → Fin 25, (∀ shown S, ¬ Disjoint S C → shows shown S ∈ S ∩ C) →
      ∀ k, 8 ≤ k → lost 17 C shows k [] < 8 := by
  refine ⟨⟨fun _ S => if h : (S ∩ C).Nonempty then h.choose else 0, fun _ S d => ?_⟩, fun shows hs k hk =>
    ((uniformDraws C shows hs k hk).2.2 hC).2.trans_lt (by norm_num)⟩
  have h := not_disjoint_iff_nonempty_inter.1 d
  simp only [dif_pos h]
  exact h.choose_spec

end RimeForced.Bounds.Witness
