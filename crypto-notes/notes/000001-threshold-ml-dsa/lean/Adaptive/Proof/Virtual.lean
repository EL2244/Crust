import Adaptive.Statement.Virtual
import Adaptive.Proof.Views

namespace Adaptive.Virtual

open Finset

variable {m : ℕ} {L U X Γ : Type} [DecidableEq L] [AddCommGroup U] [AddCommMonoid Γ]

omit [DecidableEq L] in
theorem order_nodup (as : List (Act m L)) : (order as).Nodup := by
  induction as with
  | nil => simp [order]
  | cons a as ih =>
    cases a with
    | post => exact ih
    | read => exact ih
    | corrupt i =>
      simp only [order]
      split
      · exact ih
      · rename_i hi
        rw [List.nodup_append]
        exact ⟨ih, by simp, by rintro a ha b hb rfl; simp at hb; exact hi (hb ▸ ha)⟩

omit [DecidableEq L] in
theorem order_prefix (a : Act m L) (as : List (Act m L)) : order as <+: order (a :: as) := by
  cases a with
  | post => exact List.prefix_rfl
  | read => exact List.prefix_rfl
  | corrupt i =>
    simp only [order]
    split
    · exact List.prefix_rfl
    · exact List.prefix_append _ _

omit [DecidableEq L] in
theorem mem_order (i : Fin (m + 1)) (as : List (Act m L)) : i ∈ order (.corrupt i :: as) := by
  simp only [order]; split <;> simp [*]

/-- A sum over all parties is the term of `h` and a sum over the pool. -/
theorem sum_split {M : Type} [AddCommMonoid M] (h : Fin (m + 1)) (e : {i // i ≠ h} ≃ Fin m)
    (g : Fin (m + 1) → M) : ∑ i, g i = g h + ∑ j, g (e.symm j).1 := by
  rw [← Finset.add_sum_erase _ _ (mem_univ h)]
  congr 1
  rw [Finset.sum_subtype (p := fun i => i ≠ h) _ (by simp)]
  exact Fintype.sum_equiv e _ _ fun i => by simp

/-- The tapes correspond: the elements of the parties other than `h` form the pool. -/
def tapes (total : U) (h : Fin (m + 1)) (e : {i // i ≠ h} ≃ Fin m) :
    RealTape m X total ≃ (Fin m → U × X) × X where
  toFun t := (fun j => (t.1.1 (e.symm j).1, t.2 (e.symm j).1), t.2 h)
  invFun s :=
    (⟨fun i => if c : i ≠ h then (s.1 (e ⟨i, c⟩)).1 else total - ∑ j, (s.1 j).1, by
      rw [sum_split h e]
      have : ∀ j, (if c : (e.symm j).1 ≠ h then (s.1 (e ⟨(e.symm j).1, c⟩)).1
          else total - ∑ j, (s.1 j).1) = (s.1 j).1 := fun j => by
        rw [dif_pos (e.symm j).2]; simp
      simp only [this]; simp⟩,
     fun i => if c : i ≠ h then (s.1 (e ⟨i, c⟩)).2 else s.2)
  left_inv := by
    rintro ⟨⟨u, hu⟩, x⟩
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) (funext fun i => ?_)
    · by_cases c : i ≠ h
      · simp [dif_pos c]
      · obtain rfl : i = h := not_not.mp c
        rw [sum_split i e] at hu
        simp [← hu]
    · by_cases c : i ≠ h
      · simp [dif_pos c]
      · obtain rfl : i = h := not_not.mp c
        simp
  right_inv := by
    rintro ⟨p, ξ⟩
    refine Prod.ext (funext fun j => ?_) (by simp)
    simp [dif_pos (e.symm j).2]

theorem same (f : L → U × X → Γ) (total : U) (h : Fin (m + 1)) (l : List (Fin (m + 1)))
    (e : {i // i ≠ h} ≃ Fin m) (hl : h ∉ l) (he : ∀ i, (e i : ℕ) = l.idxOf i.1)
    (t : RealTape m X total) (as : List (Act m L)) (hp : order as <+: l) :
    replay (real f total) t as = replay (ideal f total) (tapes total h e t) as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have hp' := (order_prefix a as).trans hp
    simp only [replay]
    rw [ih hp']
    congr 2
    cases a with
    | post => rfl
    | read ℓ =>
      simp only [real, ideal, simulator]
      split
      · congr 1
        have hh : h ∉ order as := fun c => hl (hp'.subset c)
        have hu : t.1.1 h = total - ∑ j, t.1.1 (e.symm j).1 := by
          have := t.1.2
          rw [sum_split h e] at this
          exact eq_sub_of_add_eq this
        rw [Finset.sum_filter, sum_split h e, if_pos hh, Finset.sum_filter]
        congr 1
        · simp [virtual, tapes, hu]
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hj : (j : ℕ) = l.idxOf (e.symm j).1 := by rw [← he]; simp
          have : (e.symm j).1 ∉ order as ↔ (order as).length ≤ j.val := by
            obtain ⟨r, rfl⟩ := hp'
            rw [hj]
            constructor
            · intro c; rw [List.idxOf_append_of_notMem c]; omega
            · intro c d
              rw [List.idxOf_append_of_mem d] at c
              exact absurd (List.idxOf_lt_length_iff.mpr d) (by omega)
          simp [this, tapes]
      · rfl
    | corrupt i =>
      have hi := mem_order i as
      have hne : i ≠ h := by rintro rfl; exact hl (hp.subset hi)
      have hidx : (order (.corrupt i :: as)).idxOf i = (e ⟨i, hne⟩ : ℕ) := by
        obtain ⟨r, rfl⟩ := hp
        rw [he, List.idxOf_append_of_mem hi]
      have hlt : (order (.corrupt i :: as)).idxOf i < m := by rw [hidx]; exact (e _).2
      simp only [real, ideal, simulator, dif_pos hlt]
      congr 1
      have : (⟨_, hlt⟩ : Fin m) = e ⟨i, hne⟩ := Fin.ext hidx
      simp [this, tapes]

/-- A list of corrupted parties that omits `h` extends to a numbering of all parties but `h`. -/
theorem numbering (o : List (Fin (m + 1))) (ho : o.Nodup) (h : Fin (m + 1)) (hA : h ∉ o) :
    ∃ (l : List (Fin (m + 1))) (e : {i // i ≠ h} ≃ Fin m),
      o <+: l ∧ h ∉ l ∧ ∀ i, (e i : ℕ) = l.idxOf i.1 := by
  let rest := (List.finRange (m + 1)).filter fun i => i ∉ o ∧ i ≠ h
  let l := o ++ rest
  have hmem : ∀ i, i ∈ l ↔ i ≠ h := by
    intro i
    simp only [l, rest, List.mem_append, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
    constructor
    · rintro (a | a)
      · rintro rfl; exact hA a
      · exact a.2
    · intro a; by_cases b : i ∈ o <;> simp [a, b]
  have hnd : l.Nodup := by
    rw [List.nodup_append]
    refine ⟨ho, (List.nodup_finRange _).filter _, ?_⟩
    rintro a ha b hb rfl
    simp [rest, ha] at hb
  have hlen : l.length = m := by
    rw [← List.toFinset_card_of_nodup hnd]
    have : l.toFinset = Finset.univ.erase h := by ext i; simp [hmem]
    simp [this]
  let g : {i // i ≠ h} → Fin m := fun i =>
    ⟨l.idxOf i.1, lt_of_lt_of_eq (List.idxOf_lt_length_iff.mpr ((hmem _).mpr i.2)) hlen⟩
  have hg : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hab => Subtype.ext ?_, by simp⟩
    exact (List.idxOf_inj ((hmem _).mpr a.2)).mp (congrArg Fin.val hab)
  exact ⟨l, Equiv.ofBijective g hg, List.prefix_append _ _, by simp [hmem], fun _ => rfl⟩

theorem claim : Claim := by
  intro m L U X Γ _ _ _ _ _ _ f total env n W hW
  refine chance_eq _ _ (fun as => ∃ h, h ∉ order as) ?_ (fun as ⟨h, hA⟩ => ?_) env n W hW
  · obtain ⟨_, e, -⟩ := numbering (m := m) [] List.nodup_nil 0 (by simp)
    exact Fintype.card_congr (tapes total 0 e)
  · obtain ⟨l, e, hp, hl, he⟩ := numbering _ (order_nodup as) h hA
    exact ⟨tapes total h e, fun t => same f total h l e hl he t as hp⟩

theorem callsClaim : CallsClaim := by
  intro m L U X Γ _ _ f as
  constructor
  · intro box box' p hb
    induction as with
    | nil => rfl
    | cons a as ih =>
      simp only [replay]
      rw [ih fun ℓ c => hb ℓ (Or.inr c)]
      congr 2
      cases a with
      | post => rfl
      | read ℓ =>
        simp only [simulator]
        split
        · rename_i c; rw [hb ℓ (Or.inl ⟨rfl, c⟩)]
        · rfl
      | corrupt => rfl
  · intro ℓ c h hh
    induction as with
    | nil => exact c.elim
    | cons a as ih =>
      have hh' : h ∉ order as := fun d => hh ((order_prefix a as).subset d)
      rcases c with ⟨-, c⟩ | c
      · exact List.mem_cons_of_mem _ (c h hh')
      · exact List.mem_cons_of_mem _ (ih c hh')

end Adaptive.Virtual
