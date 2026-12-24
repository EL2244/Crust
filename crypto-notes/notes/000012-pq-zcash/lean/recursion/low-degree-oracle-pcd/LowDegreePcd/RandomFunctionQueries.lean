import Mathlib
/-! Adaptive queries to a uniformly random function G : X → Y. -/
namespace RandomOracle
open Finset
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- the query log of the adaptive algorithm A after j queries (repeats allowed) -/
def run (A : List (X × Y) → X) (G : X → Y) : ℕ → List (X × Y)
  | 0 => []
  | j+1 => (A (run A G j), G (A (run A G j))) :: run A G j

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem run_len (A : List (X × Y) → X) (G : X → Y) (j : ℕ) : (run A G j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [run, ih]
omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem run_val (A : List (X × Y) → X) (G : X → Y) (j : ℕ) : ∀ p ∈ run A G j, p.2 = G p.1 := by
  induction j with
  | zero => simp [run]
  | succ j ih => intro p hp; rcases List.mem_cons.1 hp with h | h
                 · rw [h]
                 · exact ih p h
omit [Fintype X] [Fintype Y] [DecidableEq Y] in
theorem run_update (A : List (X × Y) → X) (G : X → Y) (x : X) (y : Y) (j : ℕ)
    (h : ∀ p ∈ run A G j, p.1 ≠ x) : run A (Function.update G x y) j = run A G j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h1 := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    have h2 : A (run A G j) ≠ x := h (_, G (A (run A G j))) (by simp [run])
    simp only [run, h1, Function.update_of_ne h2]

open Classical in
theorem step (A : List (X × Y) → X) (P : Finset (X × Y) → Prop) (j : ℕ) (ε : ℝ) (hε : 0 ≤ ε) [Nonempty Y]
    (h : ∀ D : Finset (X × Y), D.card ≤ j → (∀ p ∈ D, ∀ q ∈ D, p.1 = q.1 → p = q) → ¬ P D →
      ∀ x, (∀ p ∈ D, p.1 ≠ x) →
      ((univ.filter fun y => P (insert (x, y) D)).card : ℝ) ≤ ε * Fintype.card Y) :
    ((univ.filter fun G : X → Y => ¬ P (run A G j).toFinset ∧ P (run A G (j+1)).toFinset).card : ℝ)
      ≤ ε * Fintype.card (X → Y) := by
  set Ev := univ.filter fun G : X → Y => ¬ P (run A G j).toFinset ∧ P (run A G (j+1)).toFinset with hE
  have fresh : ∀ G ∈ Ev, ∀ p ∈ run A G j, p.1 ≠ A (run A G j) := by
    intro G hG p hp e
    obtain ⟨h1, h2⟩ := (mem_filter.1 hG).2
    have : (A (run A G j), G (A (run A G j))) = p := by
      rw [← e, ← run_val A G j p hp]
    simp only [run, List.toFinset_cons, this] at h2
    rw [insert_eq_of_mem (List.mem_toFinset.2 hp)] at h2
    exact h1 h2
  let B : Finset ((X → Y) × Y) := univ.filter fun q =>
    (¬ P (run A q.1 j).toFinset ∧ ∀ p ∈ run A q.1 j, p.1 ≠ A (run A q.1 j)) ∧
      P (insert (A (run A q.1 j), q.2) (run A q.1 j).toFinset)
  have h1 : (Ev ×ˢ (univ : Finset Y)).card ≤ B.card := by
    apply card_le_card_of_injOn
      (fun q => (Function.update q.1 (A (run A q.1 j)) q.2, q.1 (A (run A q.1 j))))
    · intro q hq
      have hq1 : q.1 ∈ Ev := (mem_product.1 (mem_coe.1 hq)).1
      have u := run_update A q.1 _ q.2 j (fresh _ hq1)
      obtain ⟨a, b⟩ := (mem_filter.1 hq1).2
      simp only [run, List.toFinset_cons] at b
      simp only [B, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, u]
      exact ⟨⟨a, fresh _ hq1⟩, b⟩
    · intro q hq q' hq' e
      have hq1 : q.1 ∈ Ev := (mem_product.1 (mem_coe.1 hq)).1
      have hq2 : q'.1 ∈ Ev := (mem_product.1 (mem_coe.1 hq')).1
      have u := run_update A q.1 _ q.2 j (fresh _ hq1)
      have u' := run_update A q'.1 _ q'.2 j (fresh _ hq2)
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have r : run A q.1 j = run A q'.1 j := by rw [← u, ← u', e1]
      rw [← r] at e1 e2
      have e3 := congrFun e1 (A (run A q.1 j))
      simp only [Function.update_self] at e3
      refine Prod.ext (funext fun x => ?_) e3
      by_cases c : x = A (run A q.1 j)
      · rw [c]; exact e2
      · have := congrFun e1 x
        simpa [Function.update_of_ne c] using this
  have h2 : (B.card : ℝ) ≤ ∑ _G : X → Y, ε * Fintype.card Y := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (s := B) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
    push_cast
    refine sum_le_sum fun G _ => ?_
    by_cases c : ¬ P (run A G j).toFinset ∧ ∀ p ∈ run A G j, p.1 ≠ A (run A G j)
    · refine le_trans ?_ (h (run A G j).toFinset
        ((List.toFinset_card_le _).trans (run_len A G j).le) ?_ c.1 (A (run A G j))
        fun p hp => c.2 p (List.mem_toFinset.1 hp))
      · norm_cast
        apply card_le_card_of_injOn Prod.snd
        · intro q hq
          obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 hq)
          have := (mem_filter.1 a).2.2
          rw [b] at this
          exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, this⟩)
        · intro q hq q' hq' e
          exact Prod.ext ((mem_filter.1 (mem_coe.1 hq)).2.trans (mem_filter.1 (mem_coe.1 hq')).2.symm) e
      · intro p hp q hq e
        refine Prod.ext e ?_
        rw [run_val A G j p (List.mem_toFinset.1 hp), run_val A G j q (List.mem_toFinset.1 hq), e]
    · have : B.filter (fun q => q.1 = G) = ∅ := by
        apply filter_eq_empty_iff.2
        intro q hq e
        have := (mem_filter.1 hq).2.1
        rw [e] at this; exact c this
      rw [this]; simp; positivity
  have h3 : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  rw [card_product, card_univ] at h1
  have h1' : (Ev.card : ℝ) * Fintype.card Y ≤ B.card := by exact_mod_cast h1
  rw [sum_const, card_univ, nsmul_eq_mul] at h2
  exact le_of_mul_le_mul_right (by nlinarith) h3

open Classical in
/-- database-property union bound: P need not be monotone -/
theorem union_bound (A : List (X × Y) → X) (P : Finset (X × Y) → Prop) (ε : ℕ → ℝ) (hε : ∀ j, 0 ≤ ε j)
    [Nonempty Y] (h0 : ¬ P ∅)
    (h : ∀ j, ∀ D : Finset (X × Y), D.card ≤ j → (∀ p ∈ D, ∀ q ∈ D, p.1 = q.1 → p = q) → ¬ P D →
      ∀ x, (∀ p ∈ D, p.1 ≠ x) →
      ((univ.filter fun y => P (insert (x, y) D)).card : ℝ) ≤ ε j * Fintype.card Y) (Q : ℕ) :
    ((univ.filter fun G : X → Y => P (run A G Q).toFinset).card : ℝ)
      ≤ (∑ j ∈ range Q, ε j) * Fintype.card (X → Y) := by
  induction Q with
  | zero => simp [run, h0]
  | succ Q ih =>
    have s := step A P Q (ε Q) (hε Q) (h Q)
    have : (univ.filter fun G : X → Y => P (run A G (Q+1)).toFinset) ⊆
        (univ.filter fun G : X → Y => P (run A G Q).toFinset) ∪
        (univ.filter fun G : X → Y => ¬ P (run A G Q).toFinset ∧ P (run A G (Q+1)).toFinset) := by
      intro G hG
      simp only [mem_filter, mem_union, mem_univ, true_and] at hG ⊢
      tauto
    have c := (card_le_card this).trans (card_union_le _ _)
    have c' := (Nat.cast_le (α := ℝ)).2 c
    push_cast at c'
    rw [sum_range_succ, add_mul]
    linarith
end RandomOracle
#print axioms RandomOracle.union_bound
