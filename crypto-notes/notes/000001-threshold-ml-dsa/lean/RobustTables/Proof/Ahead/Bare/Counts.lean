import RobustTables.Proof.Ahead.Bare.Defs

/-! # The program that draws revealed items keeps the counts of calls -/
noncomputable section
namespace RobustTables.Bare
open Common Common.KeyOnly MoulinTables Function Classical
variable {p : Profile} {α β : Type}

section General
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}
theorem calls_mono {c : Prog Q R α} {a b : ℕ} (h : Law.Calls o c a) (l : a ≤ b) : Law.Calls o c b := by
  induction c generalizing a b with
  | ret _ => trivial
  | draw _ k ih => exact fun x hx => ih x (h x hx) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
theorem calls_bind {c : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (h : Law.Calls o c a) (hf : ∀ x, Law.Calls o (f x) b) :
    Law.Calls o (c >>= f) (a + b) := by
  induction c generalizing a with
  | ret x => exact calls_mono (hf x) (Nat.le_add_left _ _)
  | draw q k ih => exact fun x hx => ih x (h x hx)
  | ask x k ih =>
    refine ⟨h.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (h.2 r)
    rwa [show a + b - (o x).toNat = a - (o x).toNat + b by have := h.1; omega]
theorem calls_map {c : Prog Q R α} (f : α → β) {a : ℕ} (h : Law.Calls o c a) : Law.Calls o (f <$> c) a :=
  calls_bind (f := fun x => pure (f x)) (b := 0) h fun _ => trivial
/-- A host that makes at most one marked call for a marked call, and none for another, keeps the count. -/
theorem calls_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Law.Calls o' (h x s) (o x).toNat) {c : Prog Q R α} {n : ℕ}
    (hc : Law.Calls o c n) (s : σ) : Law.Calls o' (c.serve h s) n := by
  induction c generalizing n s with
  | ret _ => trivial
  | draw q k ih => exact fun x hx => ih x (hc x hx) s
  | ask x k ih => exact calls_mono (calls_bind (hh x s) fun r => ih r.1 (hc.2 r.1) r.2) (Nat.add_sub_cancel' hc.1).le
theorem calls_aside {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {c : Prog (Q ⊕ Z) (Two R V) α} {n : ℕ}
    (hc : Law.Calls (Sum.elim o fun _ => false) c n) : Law.Calls o (aside ν c) n := by
  refine calls_map _ (calls_serve (fun x T => ?_) hc _)
  rcases x with x | z
  · exact ⟨le_rfl, fun _ => trivial⟩
  · simp only [keeps]; split
    · trivial
    · exact fun _ _ => trivial
end General

/-- The host inside `bare`. -/
def bareHost : (x : Bytes ⊕ Base p) → Kept × Set Item →
    Prog ((Bytes ⊕ Call p) ⊕ Item) (Two (Two (fun _ => Out) Call.Reply) Hidden) (Two (fun _ => Out) Base.Reply x × Kept × Set Item)
  | .inl z, s => (·, s) <$> lift (call (R := Two (fun _ => Out) Call.Reply) (.inl z))
  | .inr (.call x), ((U, said), made) => if U.Lets x then
      (fun r : x.Reply => (r, (U.after x, recorded said x r), madeBy made x r)) <$> lift (call (R := Two (fun _ => Out) Call.Reply) (.inr x))
    else pure (x.refuse, (U, said), made)
  | .inr (.reveal y), ((U, said), made) => (fun v => let r := U.reveal made y v; (r.1, (r.2, said), made)) <$> own (V := Hidden) y
  | .inr (.again n), s => pure (s.1.2 n, s)
theorem bare_eq (A : BasePlayer p α) : bare A = Prod.fst <$> aside Hidden.law (A.serve bareHost (({}, fun _ => none), ∅)) := by
  unfold bare; congr 3

theorem counts : Counts := fun p α A h m hl hr => by
  rw [bare_eq]
  refine ⟨calls_map _ (calls_aside _ (calls_serve (fun x s => ?_) hl _)), calls_map _ (calls_aside _ (calls_serve (fun x s => ?_) hr _))⟩ <;>
  · obtain ⟨⟨U, said⟩, made⟩ := s
    rcases x with z | x | y | n
    · exact ⟨le_rfl, fun _ => trivial⟩
    · simp only [bareHost]; split_ifs
      · exact ⟨le_rfl, fun _ => trivial⟩
      · trivial
    · exact ⟨Nat.zero_le _, fun _ => trivial⟩
    · trivial

end RobustTables.Bare
