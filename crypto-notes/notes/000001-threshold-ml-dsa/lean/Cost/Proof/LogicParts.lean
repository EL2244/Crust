import Cost.Proof.LogicCount
/-! # Options, sums and refusals, and the change between a value's code and its parts -/
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Common Val
open Data (code)
variable {α β γ : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b k m m' m'' n : ℕ}

/-- One of two kinds of value, under a tag. -/
def either (r : Rep α) (r' : Rep β) : Rep (α ⊕ β)
  | .inl a, w => w.fst = num 0 ∧ r a w.snd | .inr b, w => w.fst = num 1 ∧ r' b w.snd

/-! ## Asking for one way to hold a value

A search for Ev that a proof starts takes the first relation that it finds. These two classes name the relation first. -/
class Want (E : Library) (v : Val) (e : α) (r : Rep α) (c : outParam Code) (n : outParam ℕ) : Prop where out : Ev E v e r c n
instance {e : α} {r : Rep α} [h : Ev E v e r c n] : Want E v e r c n := ⟨h⟩
theorem Ev.want {e : α} {r : Rep α} [h : Want E v e r c n] : Ev E v e r c n := h.out
class WantCode [Data α] (E : Library) (v : Val) (e : α) (b : outParam ℕ) (c : outParam Code) (n : outParam ℕ) : Prop where
  out : Ev E v e (sized b) c n
instance [Data α] {e : α} [h : Ev E v e (sized b) c n] : WantCode E v e b c n := ⟨h⟩
theorem Ev.wantCode [Data α] {e : α} [h : WantCode E v e b c n] : Ev E v e (sized b) c n := h.out

/-! ## Sub and Join -/
section
variable {r₁ r₂ r : Rep α} {s₁ s₂ s : Rep β}
instance : Sub never r := ⟨fun _ _ h => h.elim⟩
instance : Sub r any := ⟨fun _ _ _ => trivial⟩
instance (priority := 400) [Data α] [h : Fact (a ≤ b)] : Sub (sized a : Rep α) (sized b) := ⟨fun _ _ u => ⟨u.1, u.2.trans h.out⟩⟩
instance [h : Sub r₁ r] : Sub (maybe r₁) (maybe r) := ⟨fun o _ u => by cases o; exacts [u, ⟨u.1, h.out _ _ u.2⟩]⟩
instance [h : Sub r₁ r] [h' : Sub s₁ s] : Sub (both r₁ s₁) (both r s) := ⟨fun _ _ u => ⟨h.out _ _ u.1, h'.out _ _ u.2⟩⟩
instance [h : Sub r₁ r] [h' : Sub s₁ s] : Sub (outcome r₁ s₁) (outcome r s) :=
  ⟨fun o _ u => by cases o; exacts [⟨u.1, h.out _ _ u.2⟩, ⟨u.1, h'.out _ _ u.2⟩]⟩
instance [h : Sub r₁ r] [h' : Sub s₁ s] : Sub (either r₁ s₁) (either r s) :=
  ⟨fun o _ u => by cases o; exacts [⟨u.1, h.out _ _ u.2⟩, ⟨u.1, h'.out _ _ u.2⟩]⟩
theorem Join.sub (j : Join r₁ r₂ r) : Sub r₁ r ∧ Sub r₂ r := ⟨⟨j.left⟩, ⟨j.right⟩⟩
theorem Join.of (h : Sub r₁ r) (h' : Sub r₂ r) : Join r₁ r₂ r := ⟨h.out, h'.out⟩
instance [j : Join r₁ r₂ r] : Join (maybe r₁) (maybe r₂) (maybe r) :=
  have := j.sub.1; have := j.sub.2; .of inferInstance inferInstance
instance {_ : Data γ} [j : Join r₁ r₂ r] : Join (table r₁ : Rep (γ → α)) (table r₂) (table r) :=
  have := j.sub.1; have := j.sub.2; .of inferInstance inferInstance
instance [j : Join r₁ r₂ r] [j' : Join s₁ s₂ s] : Join (both r₁ s₁) (both r₂ s₂) (both r s) :=
  have := j.sub.1; have := j.sub.2; have := j'.sub.1; have := j'.sub.2; .of inferInstance inferInstance
instance [j : Join r₁ r₂ r] [j' : Join s₁ s₂ s] : Join (outcome r₁ s₁) (outcome r₂ s₂) (outcome r s) :=
  have := j.sub.1; have := j.sub.2; have := j'.sub.1; have := j'.sub.2; .of inferInstance inferInstance
instance [j : Join r₁ r₂ r] [j' : Join s₁ s₂ s] : Join (either r₁ s₁) (either r₂ s₂) (either r s) :=
  have := j.sub.1; have := j.sub.2; have := j'.sub.1; have := j'.sub.2; .of inferInstance inferInstance
end

/-! ## A code, read by its parts -/
theorem le_pair {x y : Val} (h : (pair x y).size ≤ b) : x.size ≤ b ∧ y.size ≤ b := by simp only [Val.size] at h; omega
section
variable [Data α] [Data β]
instance : Sub (sized b : Rep (α × β)) (both (sized b) (sized b)) :=
  ⟨fun _ _ ⟨e, h⟩ => by subst e; exact ⟨⟨rfl, (le_pair h).1⟩, rfl, (le_pair h).2⟩⟩
instance : Sub (sized b : Rep (Option α)) (maybe (sized b)) :=
  ⟨fun o _ ⟨e, h⟩ => by subst e; cases o; exacts [rfl, ⟨rfl, rfl, (le_pair h).2⟩]⟩
instance : Sub (sized b : Rep (Except α β)) (outcome (sized b) (sized b)) :=
  ⟨fun o _ ⟨e, h⟩ => by subst e; cases o <;> exact ⟨rfl, rfl, (le_pair h).2⟩⟩
instance : Sub (sized b : Rep (α ⊕ β)) (either (sized b) (sized b)) :=
  ⟨fun o _ ⟨e, h⟩ => by subst e; cases o <;> exact ⟨rfl, rfl, (le_pair h).2⟩⟩
variable [i : Inj α] [i' : Inj β]
instance : Inj (α × β) := ⟨fun _ _ h => Prod.ext (i.out (Val.pair.inj h).1) (i'.out (Val.pair.inj h).2)⟩
instance : Inj (Option α) := ⟨fun x y h => by
  cases x <;> cases y <;> first | rfl | exact congrArg _ (i.out (Val.pair.inj h).2) | cases h⟩
instance : Inj (α ⊕ β) := ⟨fun x y h => by
  cases x <;> cases y <;> first | exact congrArg _ (Inj.out (Val.pair.inj h).2) | cases (Val.pair.inj h).1⟩
instance : Inj (Except α β) := ⟨fun x y h => by
  cases x <;> cases y <;> first | exact congrArg _ (Inj.out (Val.pair.inj h).2) | cases (Val.pair.inj h).1⟩
omit i i'
instance [h : Small α a] [h' : Small β b] [e : Is (a + b + 1) k] : Small (α × β) k :=
  ⟨fun x => e.out ▸ Nat.succ_le_succ (Nat.add_le_add (h.out x.1) (h'.out x.2))⟩
instance [h : Small α a] : Small (Option α) (a + 3) := ⟨fun x => by
  cases x with | none => exact Nat.le_add_left 1 _ | some x => have := h.out x; simp [code, Val.size] at *; omega⟩
end
/-- r holds options as maybe r' does. -/
class AsMaybe (r : Rep (Option α)) (r' : outParam (Rep α)) : Prop where out : ∀ o w, r o w → maybe r' o w
instance {r : Rep α} : AsMaybe (maybe r) r := ⟨fun _ _ => id⟩
instance [Data α] : AsMaybe (sized b : Rep (Option α)) (sized b) := ⟨Sub.out⟩
class AsEither (r : Rep (α ⊕ β)) (r₁ : outParam (Rep α)) (r₂ : outParam (Rep β)) : Prop where out : ∀ o w, r o w → either r₁ r₂ o w
instance {r : Rep α} {r' : Rep β} : AsEither (either r r') r r' := ⟨fun _ _ => id⟩
instance [Data α] [Data β] : AsEither (sized b : Rep (α ⊕ β)) (sized b) (sized b) := ⟨Sub.out⟩
class AsOutcome (r : Rep (Except α β)) (r₁ : outParam (Rep α)) (r₂ : outParam (Rep β)) : Prop where
  out : ∀ o w, r o w → outcome r₁ r₂ o w
instance {r : Rep α} {r' : Rep β} : AsOutcome (outcome r r') r r' := ⟨fun _ _ => id⟩
instance [Data α] [Data β] : AsOutcome (sized b : Rep (Except α β)) (sized b) (sized b) := ⟨Sub.out⟩
instance (priority := 800) [Data α] [Data β] {x : α × β} [h : Ev E v x (sized b) c m] : Ev E v x.1 (sized b) (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, (Sub.out (r' := both (sized b) (sized b)) _ _ u).1, le_rfl⟩
instance (priority := 800) [Data α] [Data β] {x : α × β} [h : Ev E v x (sized b) c m] : Ev E v x.2 (sized b) (.comp .snd c) (m + 1 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, (Sub.out (r' := both (sized b) (sized b)) _ _ u).2, le_rfl⟩

/-! ## Constructors -/
theorem Ev.tag (t : ℕ) {x : α} {y : β} {r : Rep α} {r' : Rep β} (h : Ev E v x r c m) (e : ∀ u, r x u → r' y (pair (num t) u)) :
    Ev E v y r' (.pair (.num t) c) (t.size + 1 + m + 1) :=
  ((⟨_, _, rfl, rfl, le_rfl⟩ : Ev E v () (fun _ u => u = num t) (.num t) (t.size + 1)).two h).as
    fun _ ⟨_, u, e₁, e₂, e₃⟩ => e₁ ▸ e₂ ▸ e u e₃
theorem size_tag {t : ℕ} {u : Val} (ht : t ≤ 1) (h : u.size ≤ b) : (pair (num t) u).size ≤ b + 3 := by
  have := Nat.size_le_size ht; simp only [Val.size, Nat.size_one] at *; omega
section
variable {x : α} {y : β} {r : Rep α} {r' : Rep β}
instance (priority := 900) : Ev E v (none : Option α) (maybe r) (.num 0) 1 := ⟨_, _, rfl, rfl, le_rfl⟩
instance : Ev E v (none : Option α) (maybe never) (.num 0) 1 := ⟨_, _, rfl, rfl, le_rfl⟩
instance (priority := 800) [Data α] : Ev E v (none : Option α) (sized 1) (.num 0) 1 := ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩
instance {_ : Data γ} : Ev E v (fun _ : γ => (none : Option α)) (table (maybe never)) (.num 0) 1 :=
  ⟨_, _, rfl, fun _ => get_zero _, le_rfl⟩
instance [h : Ev E v x r c m] : Ev E v (some x) (maybe r) (.pair (.num 1) c) (m + 3) := (h.tag 1 fun _ u => ⟨rfl, u⟩).le (by simp; omega)
instance (priority := 900) [h : Ev E v x r c m] : Ev E v (Sum.inl x : α ⊕ β) (either r r') (.pair (.num 0) c) (m + 3) :=
  (h.tag 0 fun _ u => ⟨rfl, u⟩).le (by simp; omega)
instance [h : Ev E v x r c m] : Ev E v (Sum.inl x : α ⊕ β) (either r never) (.pair (.num 0) c) (m + 3) :=
  (h.tag 0 fun _ u => ⟨rfl, u⟩).le (by simp; omega)
instance (priority := 900) [h : Ev E v y r' c m] : Ev E v (Sum.inr y : α ⊕ β) (either r r') (.pair (.num 1) c) (m + 3) :=
  (h.tag 1 fun _ u => ⟨rfl, u⟩).le (by simp; omega)
instance [h : Ev E v y r' c m] : Ev E v (Sum.inr y : α ⊕ β) (either never r') (.pair (.num 1) c) (m + 3) :=
  (h.tag 1 fun _ u => ⟨rfl, u⟩).le (by simp; omega)
instance (priority := 900) [h : Ev E v x r c m] : Ev E v (.error x : Except α β) (outcome r r') (.pair (.num 0) c) (m + 3) :=
  (h.tag 0 fun _ u => ⟨rfl, u⟩).le (by simp; omega)
instance [h : Ev E v x r c m] : Ev E v (.error x : Except α β) (outcome r never) (.pair (.num 0) c) (m + 3) :=
  (h.tag 0 fun _ u => ⟨rfl, u⟩).le (by simp; omega)
instance (priority := 900) [h : Ev E v y r' c m] : Ev E v (.ok y : Except α β) (outcome r r') (.pair (.num 1) c) (m + 3) :=
  (h.tag 1 fun _ u => ⟨rfl, u⟩).le (by simp; omega)
instance [h : Ev E v y r' c m] : Ev E v (.ok y : Except α β) (outcome never r') (.pair (.num 1) c) (m + 3) :=
  (h.tag 1 fun _ u => ⟨rfl, u⟩).le (by simp; omega)
variable [Data α] [Data β]
instance (priority := 800) codePair [h : Ev E v x (sized a) c m] [h' : Ev E v y (sized b) c' m'] :
    Ev E v (x, y) (sized (a + b + 1)) (.pair c c') (m + m' + 1) := (h.two h').as fun _ ⟨_, _, e, u, u'⟩ =>
  ⟨by rw [e, u.1, u'.1]; rfl, e ▸ Nat.succ_le_succ (Nat.add_le_add u.2 u'.2)⟩
instance (priority := 800) codeSome [h : Ev E v x (sized b) c m] :
    Ev E v (some x) (sized (b + 3)) (.pair (.num 1) c) (m + 3) :=
  (h.tag 1 fun _ u => ⟨by rw [u.1]; rfl, size_tag le_rfl u.2⟩).le (by simp; omega)
instance (priority := 800) codeInl [h : Ev E v x (sized b) c m] :
    Ev E v (Sum.inl x : α ⊕ β) (sized (b + 3)) (.pair (.num 0) c) (m + 3) :=
  (h.tag 0 fun _ u => ⟨by rw [u.1]; rfl, size_tag zero_le_one u.2⟩).le (by simp; omega)
instance (priority := 800) codeInr [h : Ev E v y (sized b) c m] :
    Ev E v (Sum.inr y : α ⊕ β) (sized (b + 3)) (.pair (.num 1) c) (m + 3) :=
  (h.tag 1 fun _ u => ⟨by rw [u.1]; rfl, size_tag le_rfl u.2⟩).le (by simp; omega)
instance (priority := 800) codeError [h : Ev E v x (sized b) c m] :
    Ev E v (.error x : Except α β) (sized (b + 3)) (.pair (.num 0) c) (m + 3) :=
  (h.tag 0 fun _ u => ⟨by rw [u.1]; rfl, size_tag zero_le_one u.2⟩).le (by simp; omega)
instance (priority := 800) codeOk [h : Ev E v y (sized b) c m] :
    Ev E v (.ok y : Except α β) (sized (b + 3)) (.pair (.num 1) c) (m + 3) :=
  (h.tag 1 fun _ u => ⟨by rw [u.1]; rfl, size_tag le_rfl u.2⟩).le (by simp; omega)
end
end Cost
