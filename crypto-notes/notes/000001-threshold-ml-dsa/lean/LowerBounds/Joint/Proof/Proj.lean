import Mathlib

/-! # Commuting orthogonal projections

A positive symmetric form with commuting self-adjoint idempotents `E i`. A vector splits into parts, one for each set
`U` of indices, by applying `1 - E i` for `i` in `U` and `E i` otherwise. The parts are orthogonal, and
`∑ᵢ ‖v - E i v‖² = ∑_U |U| ‖v_U‖²`. -/

open Finset

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint.Var

section Abstract
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}

structure Proj (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (E : ι → V →ₗ[ℝ] V) : Prop where
  symm : ∀ u v, B u v = B v u
  pos : ∀ v, 0 ≤ B v v
  idem : ∀ i v, E i (E i v) = E i v
  comm : ∀ i j v, E i (E j v) = E j (E i v)
  adj : ∀ i u v, B (E i u) v = B u (E i v)

def app (E : ι → V →ₗ[ℝ] V) : List ι → V → V
  | [], v => v
  | i :: l, v => app E l (v - E i v)

variable {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {E : ι → V →ₗ[ℝ] V}

theorem pyth_one {P : V →ₗ[ℝ] V} (symm : ∀ u v, B u v = B v u) (idem : ∀ v, P (P v) = P v)
    (adj : ∀ u v, B (P u) v = B u (P v)) (v : V) :
    B v v = B (P v) (P v) + B (v - P v) (v - P v) := by
  have h1 : B (P v) (P v) = B v (P v) := by rw [adj, idem]
  have h2 : B (P v) v = B v (P v) := symm _ _
  simp only [map_sub, LinearMap.sub_apply]
  linarith

theorem Proj.pyth (h : Proj B E) (i : ι) (v : V) :
    B v v = B (E i v) (E i v) + B (v - E i v) (v - E i v) :=
  pyth_one h.symm (h.idem i) (h.adj i) v

theorem app_sub (l : List ι) (u v : V) : app E l (u - v) = app E l u - app E l v := by
  induction l generalizing u v with
  | nil => rfl
  | cons i l ih =>
    simp only [app]
    rw [← ih]; congr 1; simp only [map_sub]; abel

theorem app_zero (l : List ι) : app E l (0 : V) = 0 := by
  have := app_sub (E := E) l (0 : V) 0
  simpa using this

theorem Proj.app_comm (h : Proj B E) (a : ι) (l : List ι) (v : V) :
    app E l (E a v) = E a (app E l v) := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    simp only [app]
    rw [← ih]; congr 1; simp only [map_sub]; rw [h.comm]

def OrderLe (E : ι → V →ₗ[ℝ] V) (s : Finset ι) (D : ℕ) (v : V) : Prop :=
  ∀ m : List ι, m.Nodup → (∀ i ∈ m, i ∈ s) → m.length = D + 1 → app E m v = 0

theorem Proj.sum_le [DecidableEq ι] (h : Proj B E) (s : Finset ι) :
    ∀ (D : ℕ) (v : V), OrderLe E s D v →
      ∑ i ∈ s, B (v - E i v) (v - E i v) ≤ D * B v v := by
  induction s using Finset.induction_on with
  | empty => intro D v _; simpa using mul_nonneg (Nat.cast_nonneg D) (h.pos v)
  | insert a s ha ih =>
    intro D v hv
    cases D with
    | zero =>
      have : ∀ i ∈ insert a s, B (v - E i v) (v - E i v) = 0 := by
        intro i hi
        have := hv [i] (by simp) (by simpa using hi) rfl
        simp only [app] at this
        rw [this]; simp
      rw [Finset.sum_eq_zero this]; simp
    | succ D =>
      have h1 : OrderLe E s (D + 1) (E a v) := by
        intro m hm hs hl
        rw [h.app_comm, hv m hm (fun i hi => mem_insert_of_mem (hs i hi)) hl, map_zero]
      have h2 : OrderLe E s D (v - E a v) := by
        intro m hm hs hl
        have := hv (a :: m) (List.nodup_cons.2 ⟨fun hh => ha (hs a hh), hm⟩)
          (by intro i hi; rcases List.mem_cons.1 hi with rfl | hi
              · exact mem_insert_self _ _
              · exact mem_insert_of_mem (hs i hi)) (by simp [hl])
        simpa [app] using this
      have i1 := ih _ _ h1
      have i2 := ih _ _ h2
      have split : ∀ i ∈ s, B (v - E i v) (v - E i v) =
          B (E a v - E i (E a v)) (E a v - E i (E a v)) +
          B ((v - E a v) - E i (v - E a v)) ((v - E a v) - E i (v - E a v)) := by
        intro i _
        rw [h.pyth a (v - E i v)]
        have e1 : E a (v - E i v) = E a v - E i (E a v) := by rw [map_sub, h.comm]
        have e2 : v - E i v - (E a v - E i (E a v)) = (v - E a v) - E i (v - E a v) := by
          rw [map_sub]; abel
        rw [e1, e2]
      rw [Finset.sum_insert ha, Finset.sum_congr rfl split, Finset.sum_add_distrib]
      have p := h.pyth a v
      push_cast at i1 ⊢
      rw [p]; nlinarith [h.pos (E a v), h.pos (v - E a v)]

end Abstract

section Parts
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [DecidableEq ι]
  {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {E : ι → V →ₗ[ℝ] V}

def comp (E : ι → V →ₗ[ℝ] V) : List ι → Finset ι → V → V
  | [], _, v => v
  | i :: l, U, v => if i ∈ U then comp E l U (v - E i v) else comp E l U (E i v)

theorem comp_sub : ∀ (l : List ι) (U : Finset ι) (u v : V), comp E l U (u - v) = comp E l U u - comp E l U v
  | [], _, _, _ => rfl
  | i :: l, U, u, v => by
    simp only [comp]; split_ifs
    · rw [← comp_sub l]; congr 1; rw [map_sub]; abel
    · rw [← comp_sub l, map_sub]

theorem comp_comm (h : Proj B E) (a : ι) : ∀ (l : List ι) (U : Finset ι) (v : V), comp E l U (E a v) = E a (comp E l U v)
  | [], _, _ => rfl
  | i :: l, U, v => by
    simp only [comp]; split_ifs
    · rw [← comp_comm h a l, map_sub, h.comm]
    · rw [← comp_comm h a l, h.comm]

theorem comp_insert (a : ι) : ∀ (l : List ι), a ∉ l → ∀ (U : Finset ι) (v : V), comp E l (insert a U) v = comp E l U v
  | [], _, _, _ => rfl
  | i :: l, ha, U, v => by
    have hi : i ≠ a := fun e => ha (by simp [e])
    have hl : a ∉ l := fun e => ha (by simp [e])
    simp only [comp, mem_insert, hi, false_or, comp_insert a l hl]

theorem comp_cons_sum {M : Type*} [AddCommMonoid M] (i : ι) (l : List ι) (hi : i ∉ l) (v : V) (F : Finset ι → V → M) :
    ∑ U ∈ (i :: l).toFinset.powerset, F U (comp E (i :: l) U v) =
      ∑ U ∈ l.toFinset.powerset, F U (comp E l U (E i v)) + ∑ U ∈ l.toFinset.powerset, F (insert i U) (comp E l U (v - E i v)) := by
  rw [List.toFinset_cons, sum_powerset_insert (by simpa using hi)]
  congr 1
  · refine sum_congr rfl fun U hU => ?_
    have : i ∉ U := fun h => hi (List.mem_toFinset.1 (mem_powerset.1 hU h))
    simp only [comp, this, if_false]
  · exact sum_congr rfl fun U _ => by simp only [comp, mem_insert_self, if_true, comp_insert i l hi]

theorem comp_total : ∀ (l : List ι), l.Nodup → ∀ v : V, ∑ U ∈ l.toFinset.powerset, comp E l U v = v
  | [], _, v => by simp [comp]
  | i :: l, hl, v => by
    have hi := (List.nodup_cons.1 hl).1
    have h2 := (List.nodup_cons.1 hl).2
    rw [comp_cons_sum i l hi v (fun _ x => x), comp_total l h2, comp_total l h2]; abel

theorem comp_norm (h : Proj B E) : ∀ (l : List ι), l.Nodup → ∀ v : V,
    ∑ U ∈ l.toFinset.powerset, B (comp E l U v) (comp E l U v) = B v v
  | [], _, v => by simp [comp]
  | i :: l, hl, v => by
    have hi := (List.nodup_cons.1 hl).1
    have h2 := (List.nodup_cons.1 hl).2
    rw [comp_cons_sum i l hi v (fun _ x => B x x), comp_norm h l h2, comp_norm h l h2, h.pyth i v]

theorem comp_order (h : Proj B E) : ∀ (l : List ι), l.Nodup → ∀ v : V,
    ∑ i ∈ l.toFinset, B (v - E i v) (v - E i v) = ∑ U ∈ l.toFinset.powerset, (U.card : ℝ) * B (comp E l U v) (comp E l U v)
  | [], _, v => by simp
  | a :: l, hl, v => by
    have ha := (List.nodup_cons.1 hl).1
    have h2 := (List.nodup_cons.1 hl).2
    rw [comp_cons_sum a l ha v (fun U x => (U.card : ℝ) * B x x), List.toFinset_cons, sum_insert (by simpa using ha)]
    have split : ∀ i ∈ l.toFinset, B (v - E i v) (v - E i v) = B (E a v - E i (E a v)) (E a v - E i (E a v)) +
        B ((v - E a v) - E i (v - E a v)) ((v - E a v) - E i (v - E a v)) := by
      intro i _
      rw [h.pyth a (v - E i v)]
      have e1 : E a (v - E i v) = E a v - E i (E a v) := by rw [map_sub, h.comm]
      have e2 : v - E i v - (E a v - E i (E a v)) = (v - E a v) - E i (v - E a v) := by rw [map_sub]; abel
      rw [e1, e2]
    have card : ∀ U ∈ l.toFinset.powerset, ((insert a U).card : ℝ) * B (comp E l U (v - E a v)) (comp E l U (v - E a v)) =
        (U.card : ℝ) * B (comp E l U (v - E a v)) (comp E l U (v - E a v)) + B (comp E l U (v - E a v)) (comp E l U (v - E a v)) := by
      intro U hU
      have : a ∉ U := fun e => ha (List.mem_toFinset.1 (mem_powerset.1 hU e))
      rw [card_insert_of_notMem this]; push_cast; ring
    rw [sum_congr rfl split, sum_add_distrib, comp_order h l h2, comp_order h l h2, sum_congr rfl card, sum_add_distrib,
      comp_norm h l h2]
    ring

theorem comp_orth (h : Proj B E) : ∀ (l : List ι) (U U' : Finset ι), (∃ i ∈ l, ¬ (i ∈ U ↔ i ∈ U')) → ∀ u v : V,
    B (comp E l U u) (comp E l U' v) = 0
  | [], _, _, ⟨_, hi, _⟩, _, _ => by simp at hi
  | a :: l, U, U', ⟨i, hi, hne⟩, u, v => by
    have key : ∀ (W W' : Finset ι) (x y : V), B (comp E l W (x - E a x)) (comp E l W' (E a y)) = 0 := fun W W' x y => by
      rw [comp_sub, comp_comm h, comp_comm h, ← h.adj, map_sub, h.idem, sub_self]; simp
    by_cases h1 : a ∈ U <;> by_cases h2 : a ∈ U' <;> simp only [comp, h1, h2, if_true, if_false]
    · exact comp_orth h l U U' ⟨i, (List.mem_cons.1 hi).resolve_left (by rintro rfl; exact hne (by simp [h1, h2])), hne⟩ _ _
    · exact key _ _ _ _
    · rw [h.symm]; exact key _ _ _ _
    · exact comp_orth h l U U' ⟨i, (List.mem_cons.1 hi).resolve_left (by rintro rfl; exact hne (by simp [h1, h2])), hne⟩ _ _

theorem comp_zero_of_app (h : Proj B E) : ∀ (l : List ι) (U : Finset ι) (v : V),
    app E (l.filter (· ∈ U)) v = 0 → comp E l U v = 0
  | [], _, _, hv => hv
  | i :: l, U, v, hv => by
    by_cases hi : i ∈ U
    · simp only [List.filter_cons, hi, decide_true, if_true, app] at hv
      simp only [comp, hi, if_true]; exact comp_zero_of_app h l U _ hv
    · simp only [List.filter_cons, hi, decide_false, Bool.false_eq_true, if_false] at hv
      simp only [comp, hi, if_false]
      exact comp_zero_of_app h l U _ (by rw [h.app_comm, hv, map_zero])

omit [DecidableEq ι] in
theorem app_append : ∀ (m m' : List ι) (v : V), app E (m ++ m') v = app E m' (app E m v)
  | [], _, _ => rfl
  | i :: m, m', v => by simp only [List.cons_append, app, app_append m]
end Parts

end LowerBounds.Joint.Var
