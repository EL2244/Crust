import Cost.Proof.LogicParts
/-! # Reading options, sums and refusals, and writing the code of a value from its parts -/
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Common Val
open Data (code)
variable {α β γ : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b k m m' m'' n : ℕ}

/-! ## Cases -/
/-- c gives a tagged value. The branch c'' reads v with the part under the tag, and the branch c' reads v. -/
abbrev onSome (c c' c'' : Code) : Code :=
  .comp (.ite .snd (.comp c'' (.pair .fst (.comp .snd .snd))) (.comp c' .fst)) (.pair .id c)
/-- Both branches read v with the part under the tag. -/
abbrev onTag (c c' c'' : Code) : Code := .comp (.ite (.comp .fst .snd) (.comp c'' (.pair .fst (.comp .snd .snd)))
  (.comp c' (.pair .fst (.comp .snd .snd)))) (.pair .id c)
theorem Ev.keep {x : α} {y : β} {r : Rep α} {r' : Rep β} (h : Ev E v x r c m) (h' : ∀ u, r x u → Ev E (pair v u) y r' c' m') :
    Ev E v y r' (.comp c' (.pair .id c)) (1 + m + 1 + m' + 1) :=
  ((⟨_, _, rfl, rfl, le_rfl⟩ : Ev E v () (fun _ u => u = v) .id 1).two h).comp fun _ ⟨_, u, e, e', t⟩ => e ▸ e' ▸ h' u t
theorem Ev.under {y : β} {r' : Rep β} {u : Val} (h : Ev E (pair v u.snd) y r' c m) :
    Ev E (pair v u) y r' (.comp c (.pair .fst (.comp .snd .snd))) (5 + m + 1) :=
  Ev.comp (e := ()) (r := fun _ t => t = pair v u.snd) ⟨_, 5, rfl, rfl, le_rfl⟩ fun _ t => t ▸ h
/-- The rule for a match on an option: f is the match, as a function of the option. -/
theorem Ev.caseOption {o : Option α} {r : Rep α} {r' : Rep β} (f : Option α → β) (h : Ev E v o (maybe r) c m)
    (h' : Ev E v (f none) r' c' m') (h'' : ∀ z : Held r, Ev E (pair v z.w) (f (some z.a)) r' c'' m'') :
    Ev E v (f o) r' (onSome c c' c'') (m + max m' m'' + 11) :=
  (h.keep fun u t => Ev.branch (p := o ≠ none) (t := ()) (rt := fun _ s => s = u) ⟨_, 1, rfl, rfl, le_rfl⟩
    (fun _ e => by
      subst e; cases o
      exacts [⟨fun _ g => g rfl, fun _ => t⟩, ⟨fun e => absurd (e ▸ t.1) (by simp [fst]), fun g => (g (by simp)).elim⟩])
    (fun g => by cases o; exacts [absurd rfl g, (h'' ⟨_, _, t.2⟩).under])
    fun g => by cases o; exacts [h'.inRound, (g (by simp)).elim]).le (by omega)
theorem Ev.caseTag {δ : Type} {o : δ} {r : Rep α} {s : Rep γ} {r' : Rep β} {R : Rep δ} (l : α → δ) (l' : γ → δ) (f : δ → β)
    (h : Ev E v o R c m) (split : ∀ u, R o u → (∃ x, o = l x ∧ u.fst = num 0 ∧ r x u.snd) ∨ ∃ y, o = l' y ∧ u.fst = num 1 ∧ s y u.snd)
    (h' : ∀ z : Held r, Ev E (pair v z.w) (f (l z.a)) r' c' m') (h'' : ∀ z : Held s, Ev E (pair v z.w) (f (l' z.a)) r' c'' m'') :
    Ev E v (f o) r' (onTag c c' c'') (m + max m' m'' + 13) :=
  (h.keep fun u t => Ev.branch (p := u.fst ≠ num 0) (t := ()) (rt := fun _ s => s = u.fst) ⟨_, 3, rfl, rfl, le_rfl⟩
    (fun _ e => by simp [e])
    (fun g => by rcases split u t with ⟨_, -, e, -⟩ | ⟨y, rfl, -, e⟩; exacts [absurd e g, (h'' ⟨y, _, e⟩).under])
    fun g => by
      rcases split u t with ⟨x, rfl, -, e⟩ | ⟨_, -, e, -⟩
      exacts [(h' ⟨x, _, e⟩).under, absurd (by simp [e]) g]).le (by omega)
theorem Ev.caseSum {o : α ⊕ γ} {r : Rep α} {s : Rep γ} {r' : Rep β} (f : α ⊕ γ → β) (h : Ev E v o (either r s) c m)
    (h' : ∀ z : Held r, Ev E (pair v z.w) (f (.inl z.a)) r' c' m') (h'' : ∀ z : Held s, Ev E (pair v z.w) (f (.inr z.a)) r' c'' m'') :
    Ev E v (f o) r' (onTag c c' c'') (m + max m' m'' + 13) :=
  h.caseTag .inl .inr f (fun _ t => by cases o; exacts [.inl ⟨_, rfl, t⟩, .inr ⟨_, rfl, t⟩]) h' h''
theorem Ev.caseExcept {o : Except α γ} {r : Rep α} {s : Rep γ} {r' : Rep β} (f : Except α γ → β) (h : Ev E v o (outcome r s) c m)
    (h' : ∀ z : Held r, Ev E (pair v z.w) (f (.error z.a)) r' c' m') (h'' : ∀ z : Held s, Ev E (pair v z.w) (f (.ok z.a)) r' c'' m'') :
    Ev E v (f o) r' (onTag c c' c'') (m + max m' m'' + 13) :=
  h.caseTag .error .ok f (fun _ t => by cases o; exacts [.inl ⟨_, rfl, t⟩, .inr ⟨_, rfl, t⟩]) h' h''

/-! ## Options -/
section
variable {o : Option α} {R : Rep (Option α)} {r : Rep α}
instance evElim {e : β} {f : α → β} {r₁ r₂ r' : Rep β} {s : Held r → Rep β} [h : Ev E v o R c m] [i : AsMaybe R r]
    [h' : Ev E v e r₁ c' m'] [h'' : ∀ z : Held r, Ev E (pair v z.w) (f z.a) (s z) c'' m''] [t : Const s r₂] [j : Join r₁ r₂ r'] :
    Ev E v (o.elim e f) r' (onSome c c' c'') (m + max m' m'' + 11) := by
  obtain rfl := t.out
  exact Ev.caseOption (·.elim e f) (h.as (i.out _)) (h'.as (j.left _)) fun z => (h'' z).as (j.right _)
instance {e : β} {f : α → β} {r'} [h : Ev E v (o.elim e f) r' c m] :
    Ev E v (Option.casesOn (motive := fun _ => β) o e f) r' c m := by cases o <;> exact h
instance {d : α} {r₁ r'} [h : Ev E v o R c m] [i : AsMaybe R r] [h' : Ev E v d r₁ c' m'] [j : Join r r₁ r'] :
    Ev E v (o.getD d) r' (onSome c c' .snd) (m + max m' 1 + 11) :=
  Ev.caseOption (·.getD d) (h.as (i.out _)) (h'.as (j.right _)) fun z => ⟨_, _, rfl, j.left _ _ z.ok, le_rfl⟩
instance [h : Ev E v o R c m] [i : AsMaybe R r] : Ev E v (o = none) (sized 2) (.ite c (.num 0) (.num 1)) (m + max 1 2 + 1) :=
  h.branch (p := o ≠ none) (fun u t => by
    have t := i.out _ _ t; cases o
    exacts [⟨fun _ g => g rfl, fun _ => t⟩, ⟨fun e => absurd (e ▸ t.1) (by simp [fst]), fun g => (g (by simp)).elim⟩])
    ev_false fun g => ev_true (not_not.1 g)
instance [h : Ev E v (¬ o = none) (sized a) c m] : Ev E v o.isSome (sized 2) c m := h.bool (by cases o <;> simp)
instance [h : Ev E v (o = none) (sized a) c m] : Ev E v o.isNone (sized 2) c m := h.bool (by cases o <;> simp)
instance {x : α} [h : Ev E v (o.elim False (· = x)) (sized a) c m] : Ev E v (o = some x) (sized 2) c m := h.test (by cases o <;> simp)
instance {x : α} [h : Ev E v (o = some x) (sized a) c m] : Ev E v (x ∈ o) (sized 2) c m := h.test Iff.rfl
instance {p : α → Prop} [h : Ev E v (o.elim False p) (sized a) c m] : Ev E v (∃ x, x ∈ o ∧ p x) (sized 2) c m :=
  h.test (by cases o <;> simp)
instance {p : α → Prop} [h : Ev E v (o.elim False p) (sized a) c m] : Ev E v (∃ x, o = some x ∧ p x) (sized 2) c m :=
  h.test (by cases o <;> simp)
instance {p : α → Prop} [h : Ev E v (o.elim True p) (sized a) c m] : Ev E v (∀ x, x ∈ o → p x) (sized 2) c m :=
  h.test (by cases o <;> simp)
variable {r' : Rep (Option β)}
instance {f : α → β} [h : Ev E v (o.elim none fun x => some (f x)) r' c m] : Ev E v (o.map f) r' c m := by cases o <;> exact h
instance {f : α → β} [h : Ev E v (o.map f) r' c m] : Ev E v (f <$> o) r' c m := h
instance {f : α → Option β} [h : Ev E v (o.elim none f) r' c m] : Ev E v (o.bind f) r' c m := by cases o <;> exact h
instance {f : α → Option β} [h : Ev E v (o.bind f) r' c m] : Ev E v (o >>= f) r' c m := h
instance {x : β} [h : Ev E v (some x) r' c m] : Ev E v (pure x : Option β) r' c m := h
instance {p : α → Bool} {r' : Rep (Option α)} [h : Ev E v (o.elim none fun x => if p x then some x else none) r' c m] :
    Ev E v (o.filter p) r' c m := by cases o <;> exact h
end

/-! ## Sums and refusals -/
section
variable {r : Rep α} {s : Rep γ} {r₁ r₂ r' : Rep β} {f : α → β} {g : γ → β} {t : Held r → Rep β} {t' : Held s → Rep β}
instance evSumElim {o : α ⊕ γ} {R} [h : Ev E v o R c m] [i : AsEither R r s] [h' : ∀ z : Held r, Ev E (pair v z.w) (f z.a) (t z) c' m']
    [e : Const t r₁] [h'' : ∀ z : Held s, Ev E (pair v z.w) (g z.a) (t' z) c'' m''] [e' : Const t' r₂] [j : Join r₁ r₂ r'] :
    Ev E v (Sum.elim f g o) r' (onTag c c' c'') (m + max m' m'' + 13) := by
  obtain rfl := e.out; obtain rfl := e'.out
  exact Ev.caseSum (Sum.elim f g) (h.as (i.out _)) (fun z => (h' z).as (j.left _)) fun z => (h'' z).as (j.right _)
/-- A refusal read by f, and a value read by g. -/
def refusal (f : α → β) (g : γ → β) : Except α γ → β | .error e => f e | .ok x => g x
instance evRefusal {o : Except α γ} {R} [h : Ev E v o R c m] [i : AsOutcome R r s]
    [h' : ∀ z : Held r, Ev E (pair v z.w) (f z.a) (t z) c' m'] [e : Const t r₁]
    [h'' : ∀ z : Held s, Ev E (pair v z.w) (g z.a) (t' z) c'' m''] [e' : Const t' r₂] [j : Join r₁ r₂ r'] :
    Ev E v (refusal f g o) r' (onTag c c' c'') (m + max m' m'' + 13) := by
  obtain rfl := e.out; obtain rfl := e'.out
  exact Ev.caseExcept (refusal f g) (h.as (i.out _)) (fun z => (h' z).as (j.left _)) fun z => (h'' z).as (j.right _)
instance {o : α ⊕ γ} [h : Ev E v (Sum.elim f g o) r' c m] : Ev E v (Sum.casesOn (motive := fun _ => β) o f g) r' c m := by
  cases o <;> exact h
instance {o : Except α γ} [h : Ev E v (refusal f g o) r' c m] : Ev E v (Except.casesOn (motive := fun _ => β) o f g) r' c m := by
  cases o <;> exact h
end
section
variable {o : α ⊕ γ} {x : Except α γ}
instance {r} [h : Ev E v (Sum.elim (fun _ => true) (fun _ => false) o) r c m] : Ev E v o.isLeft r c m := by cases o <;> exact h
instance {r} [h : Ev E v (Sum.elim (fun _ => false) (fun _ => true) o) r c m] : Ev E v o.isRight r c m := by cases o <;> exact h
instance {r} [h : Ev E v (Sum.elim some (fun _ => none) o) r c m] : Ev E v o.getLeft? r c m := by cases o <;> exact h
instance {r} [h : Ev E v (Sum.elim (fun _ => none) some o) r c m] : Ev E v o.getRight? r c m := by cases o <;> exact h
instance {r} [h : Ev E v (refusal (fun _ => none) some x) r c m] : Ev E v x.toOption r c m := by cases x <;> exact h
instance {r} [h : Ev E v (refusal (fun _ => false) (fun _ => true) x) r c m] : Ev E v x.toBool r c m := by cases x <;> exact h
instance {f : α → β} {r} [h : Ev E v (refusal (fun e => (.error (f e) : Except β γ)) .ok x) r c m] : Ev E v (x.mapError f) r c m := by
  cases x <;> exact h
instance {f : γ → β} {r} [h : Ev E v (refusal .error (fun y => (.ok (f y) : Except α β)) x) r c m] : Ev E v (x.map f) r c m := by
  cases x <;> exact h
end

/-! ## The code of a value, from its parts -/
theorem ev_id {r : Rep α} {x : α} (h : r x w) : Ev E w x r .id 1 := ⟨_, _, rfl, h, le_rfl⟩
theorem ev_snd {r : Rep α} {x : α} (h : r x w) : Ev E (pair v w) x r .snd 1 := ⟨_, _, rfl, h, le_rfl⟩
/-- From what r holds, c writes the value's own code, of at most b bits, in n steps. -/
class Encodes [Data α] (r : Rep α) (b : outParam ℕ) (c : outParam Code) (n : outParam ℕ) : Prop where
  out : ∀ E (z : Held r), Ev E z.w z.a (sized b) c n
section
variable [Data α] [Data β] {r : Rep α} {r' : Rep β}
theorem Ev.encoded {x : α} (h : Ev E v x r c m) [s : Encodes r b c' m'] : Ev E v x (sized b) (.comp c' c) (m + m' + 1) :=
  h.comp fun u t => s.out E ⟨x, u, t⟩
instance : Encodes (sized b : Rep α) b .id 1 := ⟨fun _ z => ev_id z.ok⟩
instance : Encodes (never : Rep α) 0 .id 1 := ⟨fun _ z => z.ok.elim⟩
instance {N : ℕ} : Encodes (upto N) (wd N) .id 1 := ⟨fun _ z => ev_id (upto_sized z.ok)⟩
theorem encodesBoth [s : Encodes r a c m] [s' : Encodes r' b c' m'] :
    Encodes (both r r') (a + b + 1) (.pair (.comp c .fst) (.comp c' .snd)) (1 + m + 1 + (1 + m' + 1) + 1) := ⟨fun E z =>
  have h1 := Ev.encoded (⟨_, _, rfl, z.ok.1, le_rfl⟩ : Ev E z.w z.a.1 r .fst 1)
  have h2 := Ev.encoded (⟨_, _, rfl, z.ok.2, le_rfl⟩ : Ev E z.w z.a.2 r' .snd 1)
  codePair (h := h1) (h' := h2)⟩
theorem encodesMaybe [s : Encodes r b c m] : Encodes (maybe r) (b + 3) (onSome .id (.num 0) (.pair (.num 1) (.comp c .snd)))
    (1 + max 1 (1 + m + 1 + 3) + 11) := ⟨fun _ z =>
  Ev.caseOption id (ev_id z.ok) ⟨_, _, rfl, ⟨rfl, Nat.le_add_left 1 _⟩, le_rfl⟩ fun y =>
    codeSome (h := (ev_snd y.ok).encoded)⟩
theorem sized_le {x : α} (h : a ≤ b) (u : sized a x w) : sized b x w := ⟨u.1, u.2.trans h⟩
theorem encodesEither [s : Encodes r a c m] [s' : Encodes r' b c' m'] : Encodes (either r r') (max a b + 3)
    (onTag .id (.pair (.num 0) (.comp c .snd)) (.pair (.num 1) (.comp c' .snd))) (1 + max (1 + m + 1 + 3) (1 + m' + 1 + 3) + 13) :=
  ⟨fun E z => Ev.caseSum id (ev_id z.ok)
    (fun y => (codeInl (h := (ev_snd y.ok).encoded)).as fun _ => sized_le (by omega))
    fun y => (codeInr (h := (ev_snd y.ok).encoded)).as fun _ => sized_le (by omega)⟩
theorem encodesOutcome [s : Encodes r a c m] [s' : Encodes r' b c' m'] : Encodes (outcome r r') (max a b + 3)
    (onTag .id (.pair (.num 0) (.comp c .snd)) (.pair (.num 1) (.comp c' .snd))) (1 + max (1 + m + 1 + 3) (1 + m' + 1 + 3) + 13) :=
  ⟨fun E z => Ev.caseExcept id (ev_id z.ok)
    (fun y => (codeError (h := (ev_snd y.ok).encoded)).as fun _ => sized_le (by omega))
    fun y => (codeOk (h := (ev_snd y.ok).encoded)).as fun _ => sized_le (by omega)⟩
variable {d j : ℕ}
instance [Encodes r a c m] [Encodes r' b c' m'] [e : Is (a + b + 1) d] [e' : Is (1 + m + 1 + (1 + m' + 1) + 1) j] :
    Encodes (both r r') d (.pair (.comp c .fst) (.comp c' .snd)) j := e.out ▸ e'.out ▸ encodesBoth
instance [Encodes r b c m] [e : Is (b + 3) d] [e' : Is (1 + max 1 (1 + m + 1 + 3) + 11) j] :
    Encodes (maybe r) d (onSome .id (.num 0) (.pair (.num 1) (.comp c .snd))) j := e.out ▸ e'.out ▸ encodesMaybe
instance [Encodes r a c m] [Encodes r' b c' m'] [e : Is (max a b + 3) d] [e' : Is (1 + max (1 + m + 1 + 3) (1 + m' + 1 + 3) + 13) j] :
    Encodes (either r r') d (onTag .id (.pair (.num 0) (.comp c .snd)) (.pair (.num 1) (.comp c' .snd))) j :=
  e.out ▸ e'.out ▸ encodesEither
instance [Encodes r a c m] [Encodes r' b c' m'] [e : Is (max a b + 3) d] [e' : Is (1 + max (1 + m + 1 + 3) (1 + m' + 1 + 3) + 13) j] :
    Encodes (outcome r r') d (onTag .id (.pair (.num 0) (.comp c .snd)) (.pair (.num 1) (.comp c' .snd))) j :=
  e.out ▸ e'.out ▸ encodesOutcome
end
/-- r holds a value in parts. A value that its own code holds needs no such step, and a second answer would slow the search. -/
class InParts (r : Rep α) : Prop where
instance {r : Rep α} {r' : Rep β} : InParts (both r r') := ⟨⟩
instance {r : Rep α} : InParts (maybe r) := ⟨⟩
instance {r : Rep α} {r' : Rep β} : InParts (either r r') := ⟨⟩
instance {r : Rep α} {r' : Rep β} : InParts (outcome r r') := ⟨⟩
instance {r : Rep α} : InParts (many r k) := ⟨⟩
instance : InParts (upto k) := ⟨⟩
instance {_ : Data α} {r : Rep β} : InParts (table r : Rep (α → β)) := ⟨⟩
section
variable [Data α] [Data β] {r : Rep α} {r' : Rep β}
/-- Variables, parts and cells of tables are encoded where a code is asked for. -/
instance (priority := 450) {x : α} [h : Var v x r c m] [InParts r] [Encodes r b c' m'] :
    Ev E v x (sized b) (.comp c' c) (m + m' + 1) := (h.out E).encoded
omit [Data β] in
instance (priority := 850) {x : α × β} [h : Ev E v x (both r r') c m] [InParts r] [Encodes r b c' m'] :
    Ev E v x.1 (sized b) (.comp c' (.comp .fst c)) (m + 1 + 1 + m' + 1) := Ev.encoded inferInstance
omit [Data α] in
instance (priority := 850) {x : α × β} [h : Ev E v x (both r r') c m] [InParts r'] [Encodes r' b c' m'] :
    Ev E v x.2 (sized b) (.comp c' (.comp .snd c)) (m + 1 + 1 + m' + 1) := Ev.encoded inferInstance
instance (priority := 390) {f : α → β} {x : α} {n : ℕ} [Source v f] [h : Ev E v f (table r') c m] [InParts r']
    [h' : Ev E v x (sized a) c' m'] [Encodes r' b c'' n] :
    Ev E v (f x) (sized b) (.comp c'' (ap .get c c')) (m + m' + 1 + 2 * a + 1 + n + 1) :=
  Ev.encoded (h.op .get h' fun _ _ hu hu' => ⟨hu'.1 ▸ hu x, Nat.mul_le_mul_left 2 hu'.2⟩)
end
end Cost
