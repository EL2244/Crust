import Model.RO.Stmt2
/-! Families of committees with other corrupt sets. -/
namespace E2E
open MM Fields Classical Skel

def Setup.recor (U : Setup) (g : Nat → Fin 128 → Bool) (h : ∀ d, ((U.com d).parties.filter (g d)).length ≤ (U.com d).f) : Setup :=
  ⟨fun d => { U.com d with cor := g d }, fun d => ⟨(U.fit d).1, (U.fit d).2.1, (U.fit d).2.2.1, h d⟩, U.fit2⟩
/-- One more party of the committee of p may be corrupted. -/
def Setup.Can (U : Setup) (p : Party) : Prop :=
  p.2.val < (U.com p.1).N ∧ (U.com p.1).cor p.2 = false ∧ ((U.com p.1).parties.filter (U.com p.1).cor).length < (U.com p.1).f
theorem filter_one (l : List (Fin 128)) (hl : l.Nodup) (g : Fin 128 → Bool) (i : Fin 128) :
    (l.filter fun j => g j || decide (j = i)).length ≤ (l.filter g).length + 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hn := List.nodup_cons.1 hl
    by_cases e : a = i
    · subst e
      have : (l.filter fun j => g j || decide (j = a)) = l.filter g := List.filter_congr fun x hx => by
        have : x ≠ a := fun z => hn.1 (z ▸ hx)
        simp [this]
      simp only [List.filter_cons, this]; split <;> split <;> simp <;> omega
    · have := ih hn.2
      simp only [List.filter_cons, e, decide_false, Bool.or_false]; split <;> simp <;> omega
/-- Index i is corrupted in each description of the class D that can tolerate it. -/
noncomputable def Setup.addOn (U : Setup) (D : Nat → Prop) (i : Fin 128) : Setup :=
  U.recor (fun d j => (U.com d).cor j || decide (j = i ∧ D d ∧ U.Can (d, i))) fun d => by
    by_cases c : D d ∧ U.Can (d, i)
    · simp only [c, and_true]
      exact Nat.le_trans (filter_one _ ((List.nodup_finRange 128).sublist List.filter_sublist) _ i) c.2.2.2
    · simp only [c, and_false, decide_false, Bool.or_false]; exact (U.fit d).2.2.2
noncomputable def Setup.add (U : Setup) (p : Party) : Setup := U.addOn (· = p.1) p.2
/-- The parties in l count as honest. -/
noncomputable def Setup.less (U : Setup) (l : List Party) : Setup :=
  U.recor (fun d j => decide ((d, j) ∉ l) && (U.com d).cor j) fun d => by
    rw [← List.filter_filter]; exact Nat.le_trans (List.length_filter_le ..) (U.fit d).2.2.2
theorem wide_add (U : Setup) (cap : Caps) (p : Party) :
    RO.wide (U.add p) cap = (RO.wide U cap).addOn (· / (cap.run + 1) = p.1) p.2 := rfl

end E2E
