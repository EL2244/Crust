import LedgerRules.QuietAdversaries
/-! Extract from a clause on the device and a fact about the leak alone. -/
namespace LedgerRules.Law
open LedgerRules.Criterion List
def ExtractAt (D : Design) (mde : Mode) (P : List Ev → Bool) (L : Leak) (accts : List Acct) (roles : List Role) : Prop := ∀ (p q : Play D accts roles) a b,
  p.good mde P = true → q.good mde P = true → p.w.ev.head?.bind Ev.blank = some a → q.w.ev.head?.bind Ev.blank = some b →
  LeakEq (L roles (again p.x.dropLast ++ [a])) (L roles (again q.x.dropLast ++ [b])) → OEq p.lt q.lt (p.seen 1) (q.seen 1) →
  ∃ q' : Play D accts roles, q'.act = q.act ∧ q'.good .any P = true ∧ OEq p.lt q'.lt (p.seen 1) (q'.seen 1) ∧
    (fair mde q'.w = true → LeakEq (L roles p.x) (L roles q'.x) ∧ OEq p.lt q'.lt (p.seen 0) (q'.seen 0))
/-- ExtractAt has no premise on jobs -/
theorem extract_all {D mde P L} (h : ∀ a C, ExtractAt D mde P L a C) : Extract D mde P L := fun a C p q x y g g' _ => h a C p q x y g g'
/-- showing again, and blanking the last event, loses nothing of the leak: a property of L on the class, no design in it -/
def Drop (P : List Ev → Bool) (L : Leak) (C : List Role) : Prop := ∀ x y a b, P x = true → P y = true → x.getLast?.bind Ev.blank = some a → y.getLast?.bind Ev.blank = some b →
  LeakEq (L C (again x.dropLast ++ [a])) (L C (again y.dropLast ++ [b])) → LeakEq (L C x) (L C y)
theorem Drop.sub {P Q : List Ev → Bool} {L C} (h : Drop P L C) (s : ∀ x, Q x = true → P x = true) : Drop Q L C := fun x y a b u v => h x y a b (s x u) (s y v)
theorem good_any {D accts roles mde P} {p : Play D accts roles} (h : p.good mde P = true) : p.good .any P = true := by
  simp only [Play.good, fair, fair0, Bool.and_eq_true] at h ⊢; exact ⟨⟨⟨⟨⟨h.1.1.1.1.1, rfl⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
theorem extract_of {D mde P L accts roles} (h : PrivAt D mde P L accts roles) (d : Drop P L roles) : ExtractAt D mde P L accts roles := fun p q a b g g' x y l e =>
  let ⟨r, r1, r2, r3, r4⟩ := (h p q g g' (d _ _ a b (good_fair g).2.2.2 (good_fair g').2.2.2 (by rw [Play.x, getLast?_reverse]; exact x) (by rw [Play.x, getLast?_reverse]; exact y) l)).1 e
  ⟨r, r1, good_any r2, seen_drop r4, fun _ => ⟨r3, r4⟩⟩
end LedgerRules.Law
