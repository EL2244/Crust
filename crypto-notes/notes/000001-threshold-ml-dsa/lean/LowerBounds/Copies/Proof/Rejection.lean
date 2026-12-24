import LowerBounds.Copies.Proof.Sched
/-! # The count when finished units can be rejected

Run one party `y` beside the coalition until the rule offers a unit that they can finish. By the tie that unit needs `y`, so
silence `y` for good and go on with another party. Units that were offered meanwhile stay blocked while only `y` runs. -/
namespace LowerBounds.Copies
open Finset Function
variable {P : Type} [DecidableEq P] [Fintype P]

/-- Unit `i` is blocked at time `V`, after the history `h`. -/
def Held (rule : Rule P) (h : List (Finset P)) (R : ℕ → Finset P) (V i : ℕ) : Prop :=
  i < V ∧ ∀ E ∈ rule (h ++ (List.range i).map R), ¬ E ⊆ (Ico i V).biUnion R

omit [Fintype P] in
theorem Held.shift {rule : Rule P} {h : List (Finset P)} {A : Finset P} {R : ℕ → Finset P} {V i : ℕ}
    (hi : Held rule (h ++ [A]) R V i) : Held rule h (cons A R) (V + 1) (i + 1) := by
  refine ⟨by have := hi.1; omega, fun E hE hs => hi.2 E ?_ (hs.trans fun x hx => ?_)⟩
  · rw [List.range_succ_eq_map, List.map_cons, List.map_map] at hE
    simpa [cons, comp_def] using hE
  · simp only [mem_biUnion, mem_Ico] at hx ⊢
    obtain ⟨_ | j, hj, hx⟩ := hx
    · omega
    · exact ⟨j, by omega, hx⟩

omit [Fintype P] in
theorem held_cons {rule : Rule P} {h : List (Finset P)} {A : Finset P} {R : ℕ → Finset P} {V : ℕ} {I : Finset ℕ}
    (hI : ∀ i ∈ I, Held rule (h ++ [A]) R V i) (h0 : ∀ E ∈ rule h, ¬ E ⊆ A ∪ (Ico 0 V).biUnion R) :
    #(insert 0 (I.image Nat.succ)) = #I + 1 ∧ ∀ i ∈ insert 0 (I.image Nat.succ), Held rule h (cons A R) (V + 1) i := by
  refine ⟨by rw [card_insert_of_notMem (by simp), card_image_of_injective _ Nat.succ_injective], fun i hi => ?_⟩
  rcases mem_insert.1 hi with rfl | hi
  · exact ⟨by omega, fun E hE => ran_cons A R V ▸ h0 E (by simpa using hE)⟩
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
    exact (hI j hj).shift

theorem hold {f : ℕ} {rule : Rule P} (hr : ∀ h, Tied f 1 (rule h)) {C : Finset P} (hC : #C = f) :
    ∀ (k m : ℕ) (h : List (Finset P)) (S : Finset P) (y : P), m ≤ k → Disjoint C S → y ∉ C → y ∉ S →
      f + #S + k < Fintype.card P → ∃ (R : ℕ → Finset P) (V : ℕ) (I : Finset ℕ), Live (f + 1) R ∧
        (∀ j, Disjoint (R j) S) ∧ (∀ i ∈ I, Held rule h R V i) ∧ ((m ≤ #I ∧ ∀ j, R j ⊆ insert y C) ∨ k ≤ #I)
  | k, 0, h, S, y, _, hd, hy, hy', _ => ⟨fun _ => insert y C, 0, ∅, fun _ => by rw [card_insert_of_notMem hy, hC],
      fun _ => disjoint_insert_left.2 ⟨hy', hd⟩, by simp, Or.inl ⟨le_rfl, fun _ => subset_rfl⟩⟩
  | 0, m + 1, _, _, _, hm, _, _, _, _ => by omega
  | k + 1, m + 1, h, S, y, hm, hd, hy, hy', hn => by
    by_cases hq : ∃ E ∈ rule h, E ⊆ insert y C
    · obtain ⟨E, hE, hs⟩ := hq
      obtain ⟨z, hz⟩ : ∃ z, z ∉ C ∪ insert y S := by
        by_contra hc
        push Not at hc
        have := card_le_card (show univ ⊆ C ∪ insert y S from fun z _ => hc z)
        have := card_union_le C (insert y S)
        have := card_insert_le y S
        rw [card_univ] at *; omega
      rw [mem_union, not_or] at hz
      have hd' : Disjoint C (insert y S) := disjoint_insert_right.2 ⟨hy, hd⟩
      obtain ⟨R, V, I, hL, hS, hI, hk⟩ := hold hr hC k k (h ++ [insert z C]) (insert y S) z le_rfl hd' hz.1 hz.2
        (by rw [card_insert_of_notMem hy']; omega)
      have hA : Disjoint (insert z C) (insert y S) := disjoint_insert_left.2 ⟨hz.2, hd'⟩
      obtain ⟨h1, h2⟩ := held_cons hI fun E' hE' hs' => (hr h).two hE hE' hC.le fun x hx => by
        rcases mem_insert.1 (hs (mem_inter.1 hx).1) with rfl | hx'
        · rcases mem_union.1 (hs' (mem_inter.1 hx).2) with h3 | h3
          · exact absurd (mem_insert_self _ _) (disjoint_left.1 hA h3)
          · obtain ⟨j, -, h3⟩ := mem_biUnion.1 h3
            exact absurd (mem_insert_self _ _) (disjoint_left.1 (hS j) h3)
        · exact hx'
      refine ⟨_, _, _, live_cons (by rw [card_insert_of_notMem hz.1, hC]) hL, ?_, h2, Or.inr (by omega)⟩
      rintro (_ | j)
      · exact hA.mono_right (subset_insert _ _)
      · exact (hS j).mono_right (subset_insert _ _)
    · obtain ⟨R, V, I, hL, hS, hI, hk⟩ := hold hr hC (k + 1) m (h ++ [insert y C]) S y (by omega) hd hy hy' hn
      have hl := live_cons (A := insert y C) (by rw [card_insert_of_notMem hy, hC]) hL
      have hS' : ∀ j, Disjoint (cons (insert y C) R j) S := by
        rintro (_ | j)
        · exact disjoint_insert_left.2 ⟨hy', hd⟩
        · exact hS j
      rcases hk with ⟨hm', hR⟩ | hk
      · obtain ⟨h1, h2⟩ := held_cons hI fun E hE hs =>
          hq ⟨E, hE, hs.trans (union_subset subset_rfl (biUnion_subset.2 fun j _ => hR j))⟩
        refine ⟨_, _, _, hl, hS', h2, Or.inl ⟨by omega, ?_⟩⟩
        rintro (_ | j)
        · exact subset_rfl
        · exact hR j
      · refine ⟨_, V + 1, I.image Nat.succ, hl, hS', fun i hi => ?_,
          Or.inr (by rwa [card_image_of_injective _ Nat.succ_injective])⟩
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
        exact (hI j hj).shift

theorem withRejection : WithRejection := fun N f hf rule hr => by
  obtain ⟨C, -, hC⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := f) (by simp; omega)
  obtain ⟨y, hy⟩ : Cᶜ.Nonempty := card_pos.1 (by simp [card_compl, hC]; omega)
  obtain ⟨R, V, I, hL, -, hI, hk⟩ := hold hr hC (N - (f + 1)) (N - (f + 1)) [] ∅ y le_rfl (by simp) (mem_compl.1 hy)
    (by simp) (by simp; omega)
  exact ⟨R, V, I, hL, hk.elim And.left id, hI⟩
end LowerBounds.Copies
