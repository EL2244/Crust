import Mathlib
/-! The list bound of the oracle proof. -/
namespace ListBound
theorem lists {X : Type*} [DecidableEq X] (n : ℕ) (P : ℕ → Finset X) (hP : ∀ i, (P i).card ≤ n) :
    ∀ (k : ℕ) (I : Finset ℕ) (Y : ℕ → Finset X), (∀ i ∈ I, (Y i).card ≤ k) →
      (∀ i ∈ I, Disjoint (Y i) (P i)) →
      (∀ i ∈ I, ∀ j ∈ I, i < j → ¬ Disjoint (Y j) (P i)) → I.card ≤ (n + 1) ^ k := by
  intro k
  induction k with
  | zero =>
    intro I Y hY _ hm
    rw [pow_zero, Finset.card_le_one]
    intro a ha b hb
    have e : ∀ i ∈ I, Y i = ∅ := fun i hi => Finset.card_eq_zero.mp (Nat.le_zero.mp (hY i hi))
    rcases lt_trichotomy a b with h | h | h
    · exact absurd (by rw [e b hb]; exact Finset.disjoint_empty_left _) (hm a ha b hb h)
    · exact h
    · exact absurd (by rw [e a ha]; exact Finset.disjoint_empty_left _) (hm b hb a ha h)
  | succ k ih =>
    intro I Y hY hd hm
    rcases I.eq_empty_or_nonempty with rfl | hne
    · simp
    have h0 : I.min' hne ∈ I := Finset.min'_mem I hne
    have sub : I.erase (I.min' hne) ⊆
        (P (I.min' hne)).biUnion (fun z => I.filter (fun j => z ∈ Y j)) := by
      intro j hj
      obtain ⟨j1, j2⟩ := Finset.mem_erase.mp hj
      have hlt : I.min' hne < j := lt_of_le_of_ne (Finset.min'_le I j j2) (Ne.symm j1)
      obtain ⟨z, z1, z2⟩ := Finset.not_disjoint_iff.mp (hm _ h0 j j2 hlt)
      exact Finset.mem_biUnion.mpr ⟨z, z2, Finset.mem_filter.mpr ⟨j2, z1⟩⟩
    have each : ∀ z ∈ P (I.min' hne), (I.filter (fun j => z ∈ Y j)).card ≤ (n + 1) ^ k := by
      intro z _
      apply ih _ (fun j => (Y j).erase z)
      · intro i hi
        obtain ⟨i1, i2⟩ := Finset.mem_filter.mp hi
        have := hY i i1
        rw [Finset.card_erase_of_mem i2]
        omega
      · intro i hi
        exact Finset.disjoint_of_subset_left (Finset.erase_subset _ _) (hd i (Finset.mem_filter.mp hi).1)
      · intro i hi j hj hij
        obtain ⟨i1, i2⟩ := Finset.mem_filter.mp hi
        obtain ⟨y, y1, y2⟩ := Finset.not_disjoint_iff.mp (hm i i1 j (Finset.mem_filter.mp hj).1 hij)
        refine Finset.not_disjoint_iff.mpr ⟨y, Finset.mem_erase.mpr ⟨?_, y1⟩, y2⟩
        rintro rfl
        exact (Finset.disjoint_left.mp (hd i i1)) i2 y2
    have c1 := Finset.card_le_card sub
    have c2 := Finset.card_biUnion_le_card_mul _ _ _ each
    have c3 : (P (I.min' hne)).card * (n + 1) ^ k ≤ n * (n + 1) ^ k := Nat.mul_le_mul_right _ (hP _)
    have c4 := Finset.card_erase_of_mem h0
    have c5 : 0 < (n + 1) ^ k := Nat.pos_of_ne_zero (by positivity)
    have c6 : (n + 1) ^ (k + 1) = n * (n + 1) ^ k + (n + 1) ^ k := by ring
    omega
end ListBound
#print axioms ListBound.lists
