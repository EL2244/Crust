import LowerBounds.Joint.Proof.Rect

/-! # Transcripts and rectangles

Fix a set `U` of parties and the coins of the others. The transcript records every message, the charged side of each
call inside `U`, and the output of each call from `U` to the outside. Each entry binds the coins of one party at a time, so
the outcomes with one transcript form a rectangle. All parties but `h` know the transcript up to the calls charged
to `h`. -/

open Finset Function

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {M A B : Type}
  (f : A → B → M) (U : Finset ι) (χ : ℕ → ι → ι → Bool)

/-- The entries of a transcript. -/
abbrev Entry (M A B : Type) := Option M × Option A × Option B

/-- The entry of the step at place `n`. -/
def Step.note (n : ℕ) (ω : ∀ i, X i) (H : ι → List M) : Step ι X M A B → Entry M A B
  | .send i j m => (if i = j then none else some (m (ω i) (H i)), none, none)
  | .call i j a b =>
      if i = j ∨ i ∉ U then (none, none, none)
      else if j ∉ U then (some (f (a (ω i) (H i)) (b (ω j) (H j))), none, none)
      else if χ n i j then (none, some (a (ω i) (H i)), none)
      else (some (f (a (ω i) (H i)) (b (ω j) (H j))), none, some (b (ω j) (H j)))

/-- The transcript. -/
def trans : List (Step ι X M A B) → (∀ i, X i) → List (Entry M A B)
  | [], _ => []
  | s :: P, ω => s.note f U χ P.length ω (histories f P ω) :: trans P ω

variable {f U χ}

/-- With one transcript and the same coins outside `U`, a party's history is fixed by its coins. -/
theorem hist_eq : ∀ (P : List (Step ι X M A B)) (ω ω' : ∀ i, X i), (∀ i ∉ U, ω i = ω' i) →
    trans f U χ P ω = trans f U χ P ω' → ∀ k, ω k = ω' k → histories f P ω k = histories f P ω' k
  | [], _, _, _, _, _, _ => rfl
  | s :: P, ω, ω', hU, ht, k, hk => by
    obtain ⟨hn, ht⟩ := List.cons.inj ht
    have ih := hist_eq P ω ω' hU ht
    cases s with
    | send i j m =>
      simp only [histories]
      by_cases hj : k = j
      · subst hj
        simp only [update_self, ih k hk, List.cons.injEq, and_true]
        by_cases hi : i = k
        · subst hi; rw [hk, ih i hk]
        · simpa [Step.note, hi] using hn
      · simp only [update_of_ne hj, ih k hk]
    | call i j a b =>
      simp only [histories]
      by_cases hj : k = j
      · subst hj
        simp only [update_self, ih k hk, List.cons.injEq, and_true]
        by_cases hi : i = k ∨ i ∉ U
        · have e : ω i = ω' i := by rcases hi with rfl | hi; exacts [hk, hU i hi]
          rw [e, ih i e, hk]
        · by_cases hk' : k ∉ U
          · simp only [Step.note, if_neg hi, if_pos hk', Prod.mk.injEq, Option.some.injEq, and_true] at hn
            rw [ih k hk] at hn; exact hn
          · by_cases hc : χ P.length i k = true
            · simp only [Step.note, if_neg hi, if_neg hk', if_pos hc, Prod.mk.injEq, Option.some.injEq, true_and,
                and_true] at hn
              rw [hn, hk]
            · simp only [Step.note, if_neg hi, if_neg hk', if_neg hc, Prod.mk.injEq, Option.some.injEq, true_and] at hn
              rw [ih k hk] at hn; exact hn.1
      · simp only [update_of_ne hj, ih k hk]

/-- Cut and paste: taking one party's coins from another outcome with the same transcript keeps the transcript. -/
theorem trans_update : ∀ (P : List (Step ι X M A B)) (ω ω' : ∀ i, X i), (∀ i ∉ U, ω i = ω' i) →
    trans f U χ P ω = trans f U χ P ω' → ∀ k, trans f U χ P (update ω k (ω' k)) = trans f U χ P ω
  | [], _, _, _, _, _ => rfl
  | s :: P, ω, ω', hU, ht, k => by
    obtain ⟨hn, ht2⟩ := List.cons.inj ht
    have ih := trans_update P ω ω' hU ht2 k
    set ν := update ω k (ω' k) with hν
    have o1 : ∀ i ∉ U, ν i = ω i := fun i hi => by
      by_cases e : i = k
      · subst e; rw [hν, update_self, hU i hi]
      · exact update_of_ne e _ _
    have pick : ∀ i, (ν i = ω i ∧ histories f P ν i = histories f P ω i) ∨
        (ν i = ω' i ∧ histories f P ν i = histories f P ω' i) := fun i => by
      by_cases e : i = k
      · have : ν i = ω' i := by subst e; exact update_self ..
        exact .inr ⟨this, hist_eq P ν ω' (fun j hj => (o1 j hj).trans (hU j hj)) (ih.trans ht2) i this⟩
      · have : ν i = ω i := update_of_ne e _ _
        exact .inl ⟨this, hist_eq P ν ω o1 ih i this⟩
    simp only [trans, ih, List.cons.injEq, and_true]
    cases s with
    | send i j m =>
      rcases pick i with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · simp only [Step.note, e1, e2]
      · rw [hn]; simp only [Step.note, e1, e2]
    | call i j a b =>
      by_cases hi : i = j ∨ i ∉ U
      · simp only [Step.note, if_pos hi]
      · by_cases hj : j ∉ U
        · simp only [Step.note, if_neg hi, if_pos hj, Prod.mk.injEq, Option.some.injEq, and_true] at hn ⊢
          rw [o1 j hj, hist_eq P ν ω o1 ih j (o1 j hj)]
          rcases pick i with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
          rw [hn, hU j hj, hist_eq P ω ω' hU ht2 j (hU j hj)]
        · by_cases hc : χ P.length i j = true
          · simp only [Step.note, if_neg hi, if_neg hj, if_pos hc, Prod.mk.injEq, Option.some.injEq, true_and,
              and_true] at hn ⊢
            rcases pick i with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]; exact hn.symm
          · simp only [Step.note, if_neg hi, if_neg hj, if_neg hc, Prod.mk.injEq, Option.some.injEq, true_and] at hn ⊢
            have eb : b (ν j) (histories f P ν j) = b (ω j) (histories f P ω j) := by
              rcases pick j with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]; exact hn.2.symm
            refine ⟨?_, eb⟩
            rw [eb]
            rcases pick i with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
            rw [hn.1, hn.2]

/-- All parties but `h` have the same coins and histories at `ω` and `ω'`. -/
def Same (f : A → B → M) (h : ι) (P : List (Step ι X M A B)) (ω ω' : ∀ i, X i) : Prop :=
  ∀ i, i ≠ h → ω i = ω' i ∧ histories f P ω i = histories f P ω' i

theorem Same.tail {h : ι} {s : Step ι X M A B} {P : List (Step ι X M A B)} {ω ω' : ∀ i, X i}
    (e : Same f h (s :: P) ω ω') : Same f h P ω ω' := fun i hi => by
  refine ⟨(e i hi).1, ?_⟩
  have := (e i hi).2
  cases s with
  | send a j m =>
    by_cases hj : i = j
    · subst hj; simp only [histories, update_self] at this; exact (List.cons.inj this).2
    · simpa only [histories, update_of_ne hj] using this
  | call a j b c =>
    by_cases hj : i = j
    · subst hj; simp only [histories, update_self] at this; exact (List.cons.inj this).2
    · simpa only [histories, update_of_ne hj] using this

/-- What the step `s`, after the steps `P`, charges to `h`. -/
def Step.cost (U : Finset ι) (χ : ℕ → ι → ι → Bool) (h : ι) (n : ℕ) : Step ι X M A B → ℕ × ℕ
  | .send .. => 0
  | .call i j _ _ => if i ≠ j ∧ i ∈ U ∧ j ∈ U then
      if χ n i j then (if i = h then (1, 0) else 0) else (if j = h then (0, 1) else 0) else 0

theorem charged_cons (h : ι) (s : Step ι X M A B) (P : List (Step ι X M A B)) :
    charged U χ h (s :: P) = s.cost U χ h P.length + charged U χ h P := by
  cases s <;> simp [charged, Step.cost]

theorem Same.head {h i j : ι} {a b} {P : List (Step ι X M A B)} {ω ω' : ∀ i, X i}
    (e : Same f h (.call i j a b :: P) ω ω') (hj : j ≠ h) :
    f (a (ω i) (histories f P ω i)) (b (ω j) (histories f P ω j)) =
      f (a (ω' i) (histories f P ω' i)) (b (ω' j) (histories f P ω' j)) := by
  have := (e j hj).2
  simp only [histories, update_self] at this; exact (List.cons.inj this).1

/-- The others know the entry of every step but a call charged to `h`. -/
theorem Same.note {h : ι} (hh : h ∈ U) {s : Step ι X M A B} {P : List (Step ι X M A B)} {ω ω' : ∀ i, X i}
    (e : Same f h (s :: P) ω ω') (hs : s.cost U χ h P.length = 0) :
    s.note f U χ P.length ω (histories f P ω) = s.note f U χ P.length ω' (histories f P ω') := by
  have t := e.tail
  cases s with
  | send i j m =>
    by_cases hij : i = j
    · simp [Step.note, hij]
    · simp only [Step.note, hij, if_false, Prod.mk.injEq, Option.some.injEq, and_true]
      by_cases hj : j = h
      · have := t i (hj ▸ hij); rw [this.1, this.2]
      · have := (e j hj).2
        simp only [histories, update_self] at this; exact (List.cons.inj this).1
  | call i j a b =>
    by_cases hi : i = j ∨ i ∉ U
    · simp only [Step.note, if_pos hi]
    · by_cases hj : j ∉ U
      · simp only [Step.note, if_neg hi, if_pos hj, e.head fun c => hj (c ▸ hh)]
      · have hin : i ≠ j ∧ i ∈ U ∧ j ∈ U := ⟨(not_or.1 hi).1, not_not.1 (not_or.1 hi).2, not_not.1 hj⟩
        by_cases hc : χ P.length i j = true
        · have := t i fun c => by simp [Step.cost, if_pos hin, if_pos hc, if_pos c] at hs
          simp only [Step.note, if_neg hi, if_neg hj, if_pos hc, this.1, this.2]
        · have hjh : j ≠ h := fun c => by simp [Step.cost, if_pos hin, if_neg hc, if_pos c] at hs
          have := t j hjh
          simp only [Step.note, if_neg hi, if_neg hj, if_neg hc]
          rw [e.head hjh, this.1, this.2]

theorem charged_of_no_calls {h : ι} : ∀ {P : List (Step ι X M A B)}, callsWithin U h P = 0 → charged U χ h P = 0
  | [], _ => rfl
  | .send .. :: P, e => charged_of_no_calls (P := P) e
  | .call i j _ _ :: P, e => by
    simp only [callsWithin, Nat.add_eq_zero_iff, ite_eq_right_iff, one_ne_zero, imp_false] at e
    simp only [charged, charged_of_no_calls e.2, add_zero]
    split_ifs with c1 c2 c3 c4 <;> first | rfl | exact absurd ⟨c1.1, c1.2.1, c1.2.2, by simp [*]⟩ e.1

/-- With no call charged to `h`, the others know the transcript. -/
theorem Same.trans_eq {h : ι} (hh : h ∈ U) : ∀ {P : List (Step ι X M A B)} {ω ω' : ∀ i, X i},
    Same f h P ω ω' → charged U χ h P = 0 → trans f U χ P ω = trans f U χ P ω'
  | [], _, _, _, _ => rfl
  | s :: P, ω, ω', e, h0 => by
    rw [charged_cons, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, Nat.add_eq_zero_iff,
      Nat.add_eq_zero_iff] at h0
    simp only [trans, e.note hh (Prod.ext h0.1.1 h0.2.1), Same.trans_eq hh e.tail (Prod.ext h0.1.2 h0.2.2)]

/-- A call charged to `h` leaves the others at most `L_A` or `L_B` entries. -/
theorem exists_notes [Fintype A] [Fintype B] [DecidableEq M] {LA LB : ℕ} (hL : Hides f LA LB) {h : ι} (hh : h ∈ U)
    (s : Step ι X M A B) (P : List (Step ι X M A B)) (ω : ∀ i, X i) :
    ∃ N : Finset (Entry M A B), (∀ ν, Same f h (s :: P) ν ω → s.note f U χ P.length ν (histories f P ν) ∈ N) ∧
      N.card ≤ LA ^ (s.cost U χ h P.length).1 * LB ^ (s.cost U χ h P.length).2 := by
  classical
  by_cases hs : s.cost U χ h P.length = 0
  · exact ⟨{s.note f U χ P.length ω (histories f P ω)}, fun ν e => mem_singleton.2 (e.note hh hs), by simp [hs]⟩
  cases s with
  | send i j m => exact absurd rfl hs
  | call i j a b =>
    have hin : i ≠ j ∧ i ∈ U ∧ j ∈ U := by by_contra c; exact hs (if_neg c)
    have hi : ¬ (i = j ∨ i ∉ U) := by simp [hin.1, hin.2.1]
    have hj : ¬ j ∉ U := not_not.2 hin.2.2
    by_cases hc : χ P.length i j = true
    · have hih : i = h := by by_contra c; exact hs (by simp only [Step.cost, if_pos hin, if_pos hc, if_neg c])
      have hjh : j ≠ h := fun c => hin.1 (hih.trans c.symm)
      refine ⟨(univ.filter fun y : A => f y (b (ω j) (histories f P ω j)) =
        f (a (ω i) (histories f P ω i)) (b (ω j) (histories f P ω j))).image fun y => (none, some y, none),
        fun ν e => ?_, card_image_le.trans ?_⟩
      · have t := e.tail j hjh
        have u := e.head hjh
        rw [t.1, t.2] at u
        simp only [Step.note, if_neg hi, if_neg hj, if_pos hc]
        exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, u⟩)
      · simpa only [Step.cost, if_pos hin, if_pos hc, if_pos hih, pow_one, pow_zero, mul_one] using hL.2.2.1 _ _
    · have hjh : j = h := by by_contra c; exact hs (by simp only [Step.cost, if_pos hin, if_neg hc, if_neg c])
      have hih : i ≠ h := fun c => hin.1 (c.trans hjh.symm)
      refine ⟨univ.image fun y : B => (some (f (a (ω i) (histories f P ω i)) y), none, some y),
        fun ν e => ?_, card_image_le.trans ?_⟩
      · have t := e.tail i hih
        simp only [Step.note, if_neg hi, if_neg hj, if_neg hc, t.1, t.2]
        exact mem_image_of_mem _ (mem_univ _)
      · simpa only [Step.cost, if_pos hin, if_neg hc, if_pos hjh, pow_one, pow_zero, one_mul, card_univ]
          using hL.2.2.2

theorem exists_trans [Fintype A] [Fintype B] [DecidableEq M] {LA LB : ℕ} (hL : Hides f LA LB) {h : ι} (hh : h ∈ U) :
    ∀ (P : List (Step ι X M A B)) (ω : ∀ i, X i), ∃ S : Finset (List (Entry M A B)),
      (∀ ω', Same f h P ω' ω → trans f U χ P ω' ∈ S) ∧
        S.card ≤ LA ^ (charged U χ h P).1 * LB ^ (charged U χ h P).2
  | [], ω => ⟨{[]}, fun _ _ => mem_singleton.2 rfl, by simp [charged]⟩
  | s :: P, ω => by
    classical
    obtain ⟨N, n1, n2⟩ := exists_notes (χ := χ) hL hh s P ω
    obtain ⟨S, s1, s2⟩ := exists_trans hL hh P ω
    refine ⟨image₂ List.cons N S, fun ν e => mem_image₂_of_mem (n1 ν e) (s1 ν e.tail),
      (card_image₂_le _ _ _).trans ((Nat.mul_le_mul n2 s2).trans (le_of_eq ?_))⟩
    rw [charged_cons, Prod.fst_add, Prod.snd_add]; ring

end LowerBounds.Joint
