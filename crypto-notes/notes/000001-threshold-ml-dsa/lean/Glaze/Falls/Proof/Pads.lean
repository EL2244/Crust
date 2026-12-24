import Glaze.Falls.Statement.Pads
import Adaptive.Proof.ZeroSum

/-! # The change of variables on edges

For a fixed list of acts the map on edges is a shear: it keeps the plain edges and moves each mixed edge by a function of
them. It turns the real system into the system of zero sums read in the new variables, and the lemma on zero sums follows. -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Falls.Pads

open Finset Adaptive
open scoped Classical

variable {N : ℕ} {A B Γ : Type} [AddCommGroup Γ] (S : A ⊕ B → Finset (Fin N))

theorem mix_sum {ι : Type} (T : Finset ι) (ℓ : B) (φ : (A → Γ) →+ Γ) (x : ι → A ⊕ B → Γ) :
    mix S ℓ φ (fun k => ∑ j ∈ T, x j k) = ∑ j ∈ T, mix S ℓ φ (x j) := by
  unfold mix
  rw [← map_sum]
  congr 1
  funext k
  rw [Finset.sum_apply]
  split_ifs <;> simp

theorem mix_sub (ℓ : B) (φ : (A → Γ) →+ Γ) (x y : A ⊕ B → Γ) :
    mix S ℓ φ (fun k => x k - y k) = mix S ℓ φ x - mix S ℓ φ y := by
  unfold mix
  rw [← map_sub]
  congr 1
  funext k
  rw [Pi.sub_apply]
  split_ifs <;> simp

theorem mix_congr (ℓ : B) (φ : (A → Γ) →+ Γ) {x y : A ⊕ B → Γ}
    (h : ∀ k, S (.inl k) = S (.inr ℓ) → x (.inl k) = y (.inl k)) : mix S ℓ φ x = mix S ℓ φ y := by
  unfold mix
  congr 1
  funext k
  split_ifs with e
  exacts [h k e, rfl]

theorem mix_pad (ℓ : B) (φ : (A → Γ) →+ Γ) (t : Tape N A B Γ) (i : Fin N) :
    mix S ℓ φ (fun k => ZeroSum.pad S t k i) = ∑ j ∈ S (.inr ℓ), mix S ℓ φ fun k => t k i j - t k j i := by
  rw [← mix_sum]
  exact mix_congr S ℓ φ fun k e => by rw [ZeroSum.pad, e]

theorem fallen_mono (a : Act N A B Γ) (as : List (Act N A B Γ)) : fallen as ⊆ fallen (a :: as) := by
  rcases a with _ | _ | _
  exacts [Subset.refl _, Subset.refl _, subset_insert _ _]

theorem corrupt_eq (as : List (Act N A B Γ)) : (ZeroSum.book S (padActs as)).corrupt = fallen as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rcases a with _ | ⟨i, ℓ | ℓ, v⟩ | i
    · exact ih
    · simp only [padActs, taken, Option.toList_some, List.singleton_append, ZeroSum.book, ZeroSum.Book.step, fallen]
      split_ifs <;> exact ih
    · simp only [padActs, taken, fallen]
      split_ifs
      · exact ih
      · simp only [Option.toList_some, List.singleton_append, ZeroSum.book, ZeroSum.Book.step]
        split_ifs <;> exact ih
    · simp only [padActs, taken, Option.toList_some, List.singleton_append, ZeroSum.book, ZeroSum.Book.step, fallen, ih]

theorem opening_sub {as : List (Act N A B Γ)} {ℓ : B} {o : ((A → Γ) →+ Γ) × Finset (Fin N)} (h : opening as ℓ = some o) :
    o.2 ⊆ fallen as := by
  induction as with
  | nil => simp [opening] at h
  | cons a as ih =>
    refine Subset.trans ?_ (fallen_mono a as)
    rcases a with ⟨ℓ', φ⟩ | a
    · simp only [opening] at h
      split_ifs at h
      · obtain rfl := Option.some.inj h
        exact Subset.refl _
      · exact ih h
    · exact ih h

/-- The final openings `O` extend those of a list. -/
def Extends (O : B → Option (((A → Γ) →+ Γ) × Finset (Fin N))) (as : List (Act N A B Γ)) : Prop :=
  ∀ ℓ, (∀ o, opening as ℓ = some o → O ℓ = some o) ∧ (opening as ℓ = none → ∀ o, O ℓ = some o → fallen as ⊆ o.2)

theorem extends_self (as : List (Act N A B Γ)) : Extends (opening as) as := fun _ =>
  ⟨fun _ h => h, fun h _ h' => by simp [h] at h'⟩

theorem Extends.tail {O : B → Option (((A → Γ) →+ Γ) × Finset (Fin N))} {a : Act N A B Γ} {as : List (Act N A B Γ)}
    (h : Extends O (a :: as)) : Extends O as := fun ℓ => by
  rcases a with ⟨ℓ', φ⟩ | a
  · refine ⟨fun o e => (h ℓ).1 o (by simp [opening, e]), fun e o e' => ?_⟩
    by_cases hl : ℓ' = ℓ
    · have := (h ℓ).1 (φ, fallen as) (by simp [opening, e, hl])
      rw [this] at e'
      obtain rfl := Option.some.inj e'
      exact Subset.refl _
    · exact (h ℓ).2 (by simp [opening, e, hl]) o e'
  · exact ⟨(h ℓ).1, fun e o e' => (fallen_mono _ as).trans ((h ℓ).2 e o e')⟩

/-- What the shear adds to a mixed edge. -/
def move (O : B → Option (((A → Γ) →+ Γ) × Finset (Fin N))) (t : Tape N A B Γ) : Tape N A B Γ
  | .inl _, _, _ => 0
  | .inr ℓ, i, j => ((O ℓ).map fun o => if i ∈ o.2 ∨ j ∈ o.2 then 0 else mix S ℓ o.1 fun k => t k i j).getD 0

theorem move_congr (O : B → Option (((A → Γ) →+ Γ) × Finset (Fin N))) {t u : Tape N A B Γ}
    (h : ∀ k, t (.inl k) = u (.inl k)) : move S O t = move S O u := by
  funext k i j
  rcases k with k | ℓ
  · rfl
  · simp only [move]
    congr 2
    funext o
    rw [mix_congr S ℓ o.1 (y := fun k => u k i j) fun k _ => by simp only [h]]

/-- The change of variables. -/
def shear (O : B → Option (((A → Γ) →+ Γ) × Finset (Fin N))) : Tape N A B Γ ≃ Tape N A B Γ where
  toFun t := t + move S O t
  invFun u := u - move S O u
  left_inv t := by
    show t + _ - _ = t
    rw [move_congr S O (t := t + move S O t) (u := t) fun k => by funext i j; simp [move], add_sub_cancel_right]
  right_inv u := by
    show u - _ + _ = u
    rw [move_congr S O (t := u - move S O u) (u := u) fun k => by funext i j; simp [move], sub_add_cancel]

theorem shear_inl (O : B → Option (((A → Γ) →+ Γ) × Finset (Fin N))) (t : Tape N A B Γ) (k : A) (i j : Fin N) :
    shear S O t (.inl k) i j = t (.inl k) i j := by simp [shear, move]

theorem shown_real (u : Tape N A B Γ) (l : List (ZeroSum.Act N (A ⊕ B) Γ)) {j : Fin N} (h : j ∈ (ZeroSum.book S l).corrupt) :
    shown (replay (ZeroSum.real S 0) u l) j = ZeroSum.masksOf u j := by
  induction l with
  | nil => simp [ZeroSum.book] at h
  | cons a l ih =>
    rcases a with ⟨i, ℓ, v⟩ | i
    · have : j ∈ (ZeroSum.book S l).corrupt := by
        simp only [ZeroSum.book, ZeroSum.Book.step] at h
        split_ifs at h <;> exact h
      simp only [replay, shown, ih this]
    · simp only [ZeroSum.book, ZeroSum.Book.step, mem_insert] at h
      simp only [replay, ZeroSum.real]
      split_ifs with hi
      · simp only [shown]
        exact ih (h.elim (fun e => e ▸ hi) id)
      · simp only [shown]
        split_ifs with e
        · rw [e]
        · exact ih (h.resolve_left fun e' => e e'.symm)

theorem real_read {O : B → Option (((A → Γ) →+ Γ) × Finset (Fin N))} (t : Tape N A B Γ) {a : Act N A B Γ}
    {as : List (Act N A B Γ)} (h : Extends O (a :: as)) :
    real S as a t = read S (ZeroSum.real S 0) as a (shear S O t) := by
  rcases a with _ | ⟨i, k | ℓ, v⟩ | i
  · rfl
  · simp only [real, read, taken, ZeroSum.real]
    split_ifs
    · simp only [ZeroSum.pad, shear_inl, Pi.zero_apply]
    · rfl
  · rcases e : opening as ℓ with _ | o
    · simp [real, read, taken, e]
    · simp only [real, read, taken, e, reduceCtorEq, if_false, ZeroSum.real]
      split_ifs with hm
      · have hi : i ∉ o.2 := fun hi => hm.1 (by rw [corrupt_eq]; exact opening_sub e hi)
        have hO := (h.tail ℓ).1 o e
        simp only [Option.map_some, Option.getD_some, Pi.zero_apply, add_zero, mix_pad, ZeroSum.Out.message.injEq, add_assoc]
        congr 1
        rw [← sum_inter_add_sum_sdiff (S (.inr ℓ)) o.2, ZeroSum.pad, ZeroSum.pad]
        have e1 : ∑ j ∈ S (.inr ℓ), (shear S O t (.inr ℓ) i j - shear S O t (.inr ℓ) j i) =
            ∑ j ∈ S (.inr ℓ), (t (.inr ℓ) i j - t (.inr ℓ) j i) +
              ∑ j ∈ S (.inr ℓ) \ o.2, mix S ℓ o.1 fun k => t k i j - t k j i := by
          rw [sdiff_eq_filter, sum_filter, ← sum_add_distrib]
          refine sum_congr rfl fun j _ => ?_
          by_cases hj : j ∈ o.2 <;> simp [shear, move, hO, hi, hj, mix_sub]
          abel
        have e2 : (∑ j ∈ S (.inr ℓ) ∩ o.2, mix S ℓ o.1 fun k =>
            (shown (replay (ZeroSum.real S 0) (shear S O t) (padActs as)) j k i).2 -
              (shown (replay (ZeroSum.real S 0) (shear S O t) (padActs as)) j k i).1) =
            ∑ j ∈ S (.inr ℓ) ∩ o.2, mix S ℓ o.1 fun k => t k i j - t k j i := sum_congr rfl fun j hj => by
          rw [shown_real S _ _ (by rw [corrupt_eq]; exact opening_sub e (mem_inter.1 hj).2)]
          exact mix_congr S ℓ _ fun k _ => by simp only [ZeroSum.masksOf, shear_inl]
        rw [e1, e, Option.map_some, Option.getD_some, e2]
        abel
      · rfl
  · simp only [real, read, taken, ZeroSum.real]
    split_ifs with hi
    · rfl
    · congr 1
      funext k j
      rcases k with k | ℓ
      · simp only [ZeroSum.masksOf, shear_inl]
      · rw [corrupt_eq] at hi
        rcases e : opening as ℓ with _ | o
        · rcases e' : O ℓ with _ | o
          · simp [ZeroSum.masksOf, shear, move, e, e']
          · have : i ∈ o.2 := (h ℓ).2 e o e' (mem_insert_self _ _)
            simp [ZeroSum.masksOf, shear, move, e, e', this]
        · have hi' : i ∉ o.2 := fun hi' => hi (opening_sub e hi')
          have hO := (h.tail ℓ).1 o e
          have m1 : (mix S ℓ o.1 fun k => (ZeroSum.masksOf (shear S O t) i k j).1) = mix S ℓ o.1 fun k => t k i j :=
            mix_congr S ℓ _ fun k _ => by simp only [ZeroSum.masksOf, shear_inl]
          have m2 : (mix S ℓ o.1 fun k => (ZeroSum.masksOf (shear S O t) i k j).2) = mix S ℓ o.1 fun k => t k j i :=
            mix_congr S ℓ _ fun k _ => by simp only [ZeroSum.masksOf, shear_inl]
          simp only [e, Option.map_some, Option.getD_some, m1, m2]
          by_cases hj : j ∈ o.2 <;> simp [ZeroSum.masksOf, shear, move, hO, hi', hj]

theorem replay_real {O : B → Option (((A → Γ) →+ Γ) × Finset (Fin N))} (t : Tape N A B Γ) (as : List (Act N A B Γ))
    (h : Extends O as) : replay (real S) t as = replay (read S (ZeroSum.real S 0)) (shear S O t) as := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [replay, replay, ih h.tail, real_read S t h]

theorem replay_read {sys sys' : System (ZeroSum.Act N (A ⊕ B) Γ) (Out N A B Γ) (Tape N A B Γ)} {u u' : Tape N A B Γ}
    (as : List (Act N A B Γ)) (h : replay sys u (padActs as) = replay sys' u' (padActs as)) :
    replay (read S sys) u as = replay (read S sys') u' as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rcases e : taken as a with _ | a'
    · rw [padActs, e] at h
      rw [replay, replay, ih h]
      simp only [read, e]
    · rw [padActs, e] at h
      obtain ⟨h1, h2⟩ := List.cons.inj h
      have h1 : sys (padActs as) a' u = sys' (padActs as) a' u' := (Prod.mk.inj h1).2
      have h2 : replay sys u (padActs as) = replay sys' u' (padActs as) := h2
      rw [replay, replay, ih h2]
      simp only [read, e, h1, h2]

theorem shift (as : List (Act N A B Γ)) (h : ∀ ℓ, ∃ j ∈ S ℓ, j ∉ fallen as) :
    ∃ φ : Tape N A B Γ ≃ Tape N A B Γ, ∀ t, replay (real S) t as = replay (ideal S) (φ t) as := by
  obtain ⟨φ, hφ⟩ := ZeroSum.shift S 0 0 (padActs as) (fun ℓ => by rw [corrupt_eq]; exact h ℓ) (by simp) (by simp)
  exact ⟨(shear S (opening as)).trans φ, fun t => (replay_real S t as (extends_self as)).trans (replay_read S as (hφ _))⟩

theorem claim : Claim := fun _ _ _ _ _ _ _ _ S env n W hW =>
  chance_eq _ _ (fun as => ∀ ℓ, ∃ j ∈ S ℓ, j ∉ fallen as) rfl (shift S) env n W hW

end Glaze.Falls.Pads

end
