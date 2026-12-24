import Adaptive.Statement.Views

namespace Adaptive

variable {Act Out Tape Tape' : Type}

/-- Each act of the list is the one that the environment chooses. -/
def Follows (env : Env Act Out) : List (Act × Out) → Prop
  | [] => True
  | e :: v => e.1 = env v ∧ Follows env v

theorem replay_fst (sys : System Act Out Tape) (t : Tape) (as : List Act) :
    (replay sys t as).map Prod.fst = as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [replay, ih]

theorem view_eq_iff (sys : System Act Out Tape) (env : Env Act Out) (t : Tape) (n : ℕ)
    (v : List (Act × Out)) :
    view sys env t n = v ↔ v.length = n ∧ Follows env v ∧ replay sys t (v.map Prod.fst) = v := by
  induction n generalizing v with
  | zero =>
    constructor
    · rintro rfl; simp [view, Follows, replay]
    · rintro ⟨h, -, -⟩; simp [view, List.length_eq_zero_iff.mp h]
  | succ n ih =>
    cases v with
    | nil => simp [view]
    | cons e v =>
      obtain ⟨a, o⟩ := e
      simp only [view, List.cons.injEq, Prod.mk.injEq, List.length_cons, Nat.add_right_cancel_iff,
        Follows, List.map_cons, replay, true_and]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have := (ih v).mp h3
        rw [h3] at h1 h2
        exact ⟨this.1, ⟨h1.symm, this.2.1⟩, by rw [← h1]; exact h2, this.2.2⟩
      · rintro ⟨h1, ⟨h2, h3⟩, h4, h5⟩
        have := (ih v).mpr ⟨h1, h3, h5⟩
        rw [this]
        exact ⟨⟨h2.symm, by rw [← h2]; exact h4⟩, rfl⟩

/-- If each good list of acts has a bijection of tapes that keeps the outputs, then events that
imply a good list have one chance in both systems, for each adaptive environment. -/
theorem chance_eq [Fintype Tape] [Fintype Tape'] (sys : System Act Out Tape)
    (sys' : System Act Out Tape') (Good : List Act → Prop)
    (hc : Fintype.card Tape = Fintype.card Tape')
    (h : ∀ as, Good as → ∃ φ : Tape ≃ Tape', ∀ t, replay sys t as = replay sys' (φ t) as)
    (env : Env Act Out) (n : ℕ) (W : List (Act × Out) → Prop)
    (hW : ∀ v, W v → Good (v.map Prod.fst)) :
    chance sys env n W = chance sys' env n W := by
  classical
  unfold chance
  rw [hc]
  congr 2
  apply Nat.card_congr
  choose φ hφ using h
  have key : ∀ v (hv : W v) t, view sys env t n = v ↔ view sys' env (φ _ (hW v hv) t) n = v := by
    intro v hv t
    rw [view_eq_iff, view_eq_iff, hφ _ (hW v hv) t]
  refine
    { toFun := fun t => ⟨φ _ (hW _ t.2) t.1, by rw [(key _ t.2 t.1).mp rfl]; exact t.2⟩
      invFun := fun u => ⟨(φ _ (hW _ u.2)).symm u.1, by
        rw [(key _ u.2 _).mpr (by rw [Equiv.apply_symm_apply])]; exact u.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨t, ht⟩
    have e := (key _ ht t).mp rfl
    apply Subtype.ext
    simp only
    have : ∀ v (hv : W v), v = view sys env t n →
        (φ _ (hW v hv)).symm (φ _ (hW _ ht) t) = t := by
      rintro v hv rfl; simp
    exact this _ (by rw [e]; exact ht) e
  · rintro ⟨u, hu⟩
    have e := (key _ hu ((φ _ (hW _ hu)).symm u)).mpr (by rw [Equiv.apply_symm_apply])
    apply Subtype.ext
    simp only
    have : ∀ v (hv : W v), v = view sys' env u n →
        φ _ (hW v hv) ((φ _ (hW _ hu)).symm u) = u := by
      rintro v hv rfl; simp
    exact this _ (by rw [e]; exact hu) e

end Adaptive
