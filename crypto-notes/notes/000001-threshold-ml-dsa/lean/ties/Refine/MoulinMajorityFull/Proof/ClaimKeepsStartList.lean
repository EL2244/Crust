import Mathlib
namespace Refine.MoulinMajorityFull
variable {α β γ : Type}

theorem find_filter_map (A : List α) (B : List β) (P : α → Bool) (Q : β → Bool) (f : α → γ) (g : β → γ) (R : γ → Bool)
    (e : (A.filter P).map f = (B.filter Q).map g) :
    (A.find? fun a => P a && R (f a)).map f = (B.find? fun b => Q b && R (g b)).map g := by
  induction A generalizing B with
  | nil =>
    simp only [List.filter_nil, List.map_nil] at e
    simp only [List.find?_nil, Option.map_none]
    induction B with
    | nil => rfl
    | cons b B ih =>
      by_cases hq : Q b
      · simp [hq] at e
      · simp only [List.filter_cons, hq, Bool.false_eq_true, if_false] at e
        simp only [List.find?_cons, hq, Bool.false_and]
        exact ih e
  | cons a A ih =>
    by_cases hp : P a
    ·
      simp only [List.filter_cons, hp, if_true, List.map_cons] at e
      induction B with
      | nil => simp at e
      | cons b B ihB =>
        by_cases hq : Q b
        · simp only [List.filter_cons, hq, if_true, List.map_cons, List.cons.injEq] at e
          obtain ⟨e1, e2⟩ := e
          simp only [List.find?_cons, hp, hq, Bool.true_and, e1]
          cases hr : R (g b)
          · simp only []; exact ih B e2
          · simp; exact e1
        · simp only [List.filter_cons, hq, Bool.false_eq_true, if_false] at e
          simp only [List.find?_cons, hq, Bool.false_and]
          have := ihB (by simpa [List.filter_cons, hp, List.map_cons] using e)
          simpa [List.find?_cons, hp] using this
    · simp only [List.filter_cons, hp, Bool.false_eq_true, if_false] at e
      simp only [List.find?_cons, hp, Bool.false_and]
      exact ih B e

theorem erase_filter_map [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] (A : List α) (B : List β) (P : α → Bool) (Q : β → Bool) (f : α → γ)
    (g : β → γ) (R : γ → Bool) (e : (A.filter P).map f = (B.filter Q).map g) {a : α} {b : β}
    (ha : A.find? (fun a => P a && R (f a)) = some a) (hb : B.find? (fun b => Q b && R (g b)) = some b) :
    ((A.erase a).filter P).map f = ((B.erase b).filter Q).map g := by
  induction A generalizing B with
  | nil => simp at ha
  | cons x A ih =>
    by_cases hp : P x
    · simp only [List.filter_cons, hp, if_true, List.map_cons] at e
      induction B with
      | nil => simp at e
      | cons y B ihB =>
        by_cases hq : Q y
        · simp only [List.filter_cons, hq, if_true, List.map_cons, List.cons.injEq] at e
          obtain ⟨e1, e2⟩ := e
          by_cases hr : R (f x)
          · have hxa : x = a := by simpa [List.find?_cons, hp, hr] using ha
            have hyb : y = b := by
              have hr' : R (g y) = true := by rw [← e1]; exact hr
              simpa [List.find?_cons, hq, hr'] using hb
            subst hxa; subst hyb
            simp only [List.erase_cons_head]
            exact e2
          · have hr' : R (g y) = false := by rw [← e1]; simpa using hr
            have ha' : A.find? (fun a => P a && R (f a)) = some a := by simpa [List.find?_cons, hp, hr] using ha
            have hb' : B.find? (fun b => Q b && R (g b)) = some b := by simpa [List.find?_cons, hq, hr'] using hb
            have hxa : x ≠ a := by
              intro h0; subst h0
              have := List.find?_some ha'
              simp [hr] at this
            have hyb : y ≠ b := by
              intro h0; subst h0
              have := List.find?_some hb'
              simp [hr'] at this
            rw [List.erase_cons_tail (by simpa using hxa), List.erase_cons_tail (by simpa using hyb)]
            simp only [List.filter_cons, hp, hq, if_true, List.map_cons, e1, ih B e2 ha' hb']
        · simp only [List.filter_cons, hq, Bool.false_eq_true, if_false] at e
          have hb' : B.find? (fun b => Q b && R (g b)) = some b := by simpa [List.find?_cons, hq] using hb
          have hyb : y ≠ b := by
            intro h0; subst h0
            have := List.find?_some hb'
            simp [hq] at this
          conv_rhs => rw [List.erase_cons_tail (by simpa using hyb)]
          simp only [List.filter_cons, hq, Bool.false_eq_true, if_false]
          exact ihB hb' (by simpa [List.filter_cons, hp, List.map_cons] using e)
    · simp only [List.filter_cons, hp, Bool.false_eq_true, if_false] at e
      have ha' : A.find? (fun a => P a && R (f a)) = some a := by simpa [List.find?_cons, hp] using ha
      have hxa : x ≠ a := by
        intro h0; subst h0
        have := List.find?_some ha'
        simp [hp] at this
      rw [List.erase_cons_tail (by simpa using hxa)]
      simp only [List.filter_cons, hp, Bool.false_eq_true, if_false]
      exact ih B e ha' hb
end Refine.MoulinMajorityFull
