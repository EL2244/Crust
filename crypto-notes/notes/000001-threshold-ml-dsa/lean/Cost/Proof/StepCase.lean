import Cost.Proof.Step
import Cost.Proof.LogicOption
/-! # Cases and shared values, for programs and steps

A match is read by naming it as a function f of the value that it tests. once computes a value one time. -/
noncomputable section
set_option linter.unusedVariables false
namespace Cost
open Classical Common Val
open Data (code)
open scoped ENNReal
variable {Q α β γ ε σ : Type} {R : Q → Type} {δ : ℝ≥0∞} {J : Port Q R} {E : Library} {Φ : σ → ℕ} {S S₁ S₂ S' : Rep σ}
  {re : Rep ε} {v : Val} {r : Rep α} {s : Rep γ} {r' r₁ r₂ : Rep β} {c c' c'' : Code} {n n' n'' : ℕ}

/-! ## Programs -/
theorem Ex.once {x : α} (k : α → Prog Q R β) (h : Ev E v x r c n) (h' : ∀ z : Held r, Ex E δ J (pair v z.w) (k z.a) r' c' n') :
    Ex E δ J v (k x) r' (.comp c' (.pair .id c)) (n + n' + 3) :=
  Ex.bind (p := Pure.pure x) (f := fun _ => r') (h := Ex.pure (h := h)) (h' := h')
instance (priority := 900) Ex.elimAs {o : Option α} {T : Rep (Option α)} {p : Prog Q R β} {k : α → Prog Q R β} {f : Held r → Rep β}
    [h : Ev E v o T c n] [i : AsMaybe T r] [h' : Ex E δ J v p r₁ c' n']
    [h'' : ∀ z : Held r, Ex E δ J (pair v z.w) (k z.a) (f z) c'' n''] [e : Const f r₂] [j : Join r₁ r₂ r'] :
    Ex E δ J v (o.elim p k) r' (orElse c c'' c') (n + max n' n'' + 11) := Ex.elim (h := h.as (i.out _))
theorem Ex.caseOption {o : Option α} (f : Option α → Prog Q R β) (h : Ev E v o (maybe r) c n) (h' : Ex E δ J v (f none) r' c' n')
    (h'' : ∀ z : Held r, Ex E δ J (pair v z.w) (f (some z.a)) r' c'' n'') :
    Ex E δ J v (f o) r' (orElse c c'' c') (n + max n' n'' + 11) := by
  have := Ex.elim (f := fun _ => r') (k := fun a => f (some a)) (h := h) (h' := h') (h'' := h'') (r' := r')
  cases o <;> exact this
theorem Ex.caseTag {X : Type} {o : X} {T : Rep X} (l : α → X) (l' : γ → X) (f : X → Prog Q R β) (h : Ev E v o T c n)
    (split : ∀ u, T o u → (∃ x, o = l x ∧ u.fst = num 0 ∧ r x u.snd) ∨ ∃ y, o = l' y ∧ u.fst = num 1 ∧ s y u.snd)
    (h' : ∀ z : Held r, Ex E δ J (pair v z.w) (f (l z.a)) r' c' n') (h'' : ∀ z : Held s, Ex E δ J (pair v z.w) (f (l' z.a)) r' c'' n'') :
    Ex E δ J v (f o) r' (onTag c c' c'') (n + max n' n'' + 13) := by
  obtain ⟨u, m, h1, h2, h3⟩ := h.out
  refine ⟨?_⟩
  rw [run, run]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (run E c v) _) _)
  rw [h1]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (if u.fst = num 0 then _ else _) _) _)
  rcases split u h2 with ⟨x, rfl, e, t⟩ | ⟨x, rfl, e, t⟩
  · rw [if_pos e]
    refine (((h' ⟨x, _, t⟩).out.right' _).right' _).right _ ?_
    rintro b _ g ⟨_, ⟨y, ⟨k1, k2⟩, rfl⟩, rfl⟩
    exact ⟨k1, by simp only; omega⟩
  · rw [if_neg (by simp [e])]
    refine (((h'' ⟨x, _, t⟩).out.right' _).right' _).right _ ?_
    rintro b _ g ⟨_, ⟨y, ⟨k1, k2⟩, rfl⟩, rfl⟩
    exact ⟨k1, by simp only; omega⟩
theorem Ex.caseSum {o : α ⊕ γ} (f : α ⊕ γ → Prog Q R β) (h : Ev E v o (either r s) c n)
    (h' : ∀ z : Held r, Ex E δ J (pair v z.w) (f (.inl z.a)) r' c' n') (h'' : ∀ z : Held s, Ex E δ J (pair v z.w) (f (.inr z.a)) r' c'' n'') :
    Ex E δ J v (f o) r' (onTag c c' c'') (n + max n' n'' + 13) :=
  Ex.caseTag .inl .inr f h (fun _ t => by cases o; exacts [.inl ⟨_, rfl, t⟩, .inr ⟨_, rfl, t⟩]) h' h''
theorem Ex.caseExcept {o : Except α γ} (f : Except α γ → Prog Q R β) (h : Ev E v o (outcome r s) c n)
    (h' : ∀ z : Held r, Ex E δ J (pair v z.w) (f (.error z.a)) r' c' n') (h'' : ∀ z : Held s, Ex E δ J (pair v z.w) (f (.ok z.a)) r' c'' n'') :
    Ex E δ J v (f o) r' (onTag c c' c'') (n + max n' n'' + 13) :=
  Ex.caseTag .error .ok f h (fun _ t => by cases o; exacts [.inl ⟨_, rfl, t⟩, .inr ⟨_, rfl, t⟩]) h' h''

/-! ## Steps -/
/-- The input gains the value of c, and the state stays. -/
abbrev gain (c : Code) : Code := .pair (.pair .fst (.comp c .fst)) .snd
theorem St.once {x : α} (k : α → Steps ε σ R β) (h : Ev E v x r c n)
    (h' : ∀ z : Held r, St E δ J Φ re (pair v z.w) S (k z.a) r' S' c' n') :
    St E δ J Φ re v S (k x) r' S' (.comp c' (gain c)) (n + n' + 7) := ⟨fun a t hS => by
  obtain ⟨u, m, h1, h2, h3⟩ := h.out
  simp only [run]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (Prog.bind (run E c v) _) _) _) _)
  rw [h1]
  exact ((h' ⟨x, u, h2⟩).out a t hS).right _ fun b y g ⟨k1, k2, k3⟩ => ⟨k1, k2, by simp only; omega⟩⟩
instance (priority := 900) St.elimAs {o : Option α} {T : Rep (Option α)} {m : Steps ε σ R β} {k : α → Steps ε σ R β}
    {f : Held r → Rep β} {g : Held r → Rep σ} [h : Ev E v o T c n] [i : AsMaybe T r] [h' : St E δ J Φ re v S m r₁ S₁ c' n']
    [h'' : ∀ z : Held r, St E δ J Φ re (pair v z.w) S (k z.a) (f z) (g z) c'' n''] [e : Const f r₂] [d : Drop g S₂]
    [j : Join r₁ r₂ r'] [j' : Join S₁ S₂ S'] :
    St E δ J Φ re v S (o.elim m k) r' S' (orElse' c c'' c') (n + max n' n'' + 19) := St.elim (h := h.as (i.out _))
theorem St.caseOption {o : Option α} (f : Option α → Steps ε σ R β) (h : Ev E v o (maybe r) c n)
    (h' : St E δ J Φ re v S (f none) r' S' c' n') (h'' : ∀ z : Held r, St E δ J Φ re (pair v z.w) S (f (some z.a)) r' S' c'' n'') :
    St E δ J Φ re v S (f o) r' S' (orElse' c c'' c') (n + max n' n'' + 19) := by
  have := St.elim (f := fun _ => r') (g := fun _ => S') (k := fun a => f (some a)) (h := h) (h' := h') (h'' := h'') (r' := r')
    (S' := S')
  cases o <;> exact this
/-- Both branches read the input with the part under the tag, and the state. -/
abbrev onTag' (c c' c'' : Code) : Code := let next : Code := .pair (.pair (.comp .fst .fst) (.comp .snd .snd)) (.comp .snd .fst)
  .comp (.ite (.comp .fst .snd) (.comp c'' next) (.comp c' next)) (.pair .id (.comp c .fst))
theorem St.caseTag {X : Type} {o : X} {T : Rep X} (l : α → X) (l' : γ → X) (f : X → Steps ε σ R β) (h : Ev E v o T c n)
    (split : ∀ u, T o u → (∃ x, o = l x ∧ u.fst = num 0 ∧ r x u.snd) ∨ ∃ y, o = l' y ∧ u.fst = num 1 ∧ s y u.snd)
    (h' : ∀ z : Held r, St E δ J Φ re (pair v z.w) S (f (l z.a)) r' S' c' n')
    (h'' : ∀ z : Held s, St E δ J Φ re (pair v z.w) S (f (l' z.a)) r' S' c'' n'') :
    St E δ J Φ re v S (f o) r' S' (onTag' c c' c'') (n + max n' n'' + 21) := ⟨fun a t hS => by
  obtain ⟨u, m, h1, h2, h3⟩ := h.out
  rw [onTag', run, run]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (run E c v) _) _) _)
  rw [h1]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (if u.fst = num 0 then _ else _) _) _)
  rcases split u h2 with ⟨x, rfl, e, p⟩ | ⟨x, rfl, e, p⟩
  · rw [if_pos e]
    refine ((((h' ⟨x, _, p⟩).out a t hS).right' _).right' _).right _ ?_
    rintro b _ g ⟨_, ⟨y, ⟨k1, k2, k3⟩, rfl⟩, rfl⟩
    exact ⟨k1, k2, by simp only; omega⟩
  · rw [if_neg (by simp [e])]
    refine ((((h'' ⟨x, _, p⟩).out a t hS).right' _).right' _).right _ ?_
    rintro b _ g ⟨_, ⟨y, ⟨k1, k2, k3⟩, rfl⟩, rfl⟩
    exact ⟨k1, k2, by simp only; omega⟩⟩
theorem St.caseSum {o : α ⊕ γ} (f : α ⊕ γ → Steps ε σ R β) (h : Ev E v o (either r s) c n)
    (h' : ∀ z : Held r, St E δ J Φ re (pair v z.w) S (f (.inl z.a)) r' S' c' n')
    (h'' : ∀ z : Held s, St E δ J Φ re (pair v z.w) S (f (.inr z.a)) r' S' c'' n'') :
    St E δ J Φ re v S (f o) r' S' (onTag' c c' c'') (n + max n' n'' + 21) :=
  St.caseTag .inl .inr f h (fun _ t => by cases o; exacts [.inl ⟨_, rfl, t⟩, .inr ⟨_, rfl, t⟩]) h' h''
theorem St.caseExcept {o : Except α γ} (f : Except α γ → Steps ε σ R β) (h : Ev E v o (outcome r s) c n)
    (h' : ∀ z : Held r, St E δ J Φ re (pair v z.w) S (f (.error z.a)) r' S' c' n')
    (h'' : ∀ z : Held s, St E δ J Φ re (pair v z.w) S (f (.ok z.a)) r' S' c'' n'') :
    St E δ J Φ re v S (f o) r' S' (onTag' c c' c'') (n + max n' n'' + 21) :=
  St.caseTag .error .ok f h (fun _ t => by cases o; exacts [.inl ⟨_, rfl, t⟩, .inr ⟨_, rfl, t⟩]) h' h''
/-- A step that was certified apart, on an input that c makes. -/
theorem St.call {m : Steps ε σ R β} {x : α} (h : Ev E v x r c n) (h' : ∀ w, r x w → St E δ J Φ re w S m r' S' c' n') :
    St E δ J Φ re v S m r' S' (.comp c' (.pair (.comp c .fst) .snd)) (n + n' + 5) := ⟨fun a t hS => by
  obtain ⟨u, k, h1, h2, h3⟩ := h.out
  simp only [run]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (run E c v) _) _) _)
  rw [h1]
  exact ((h' u h2).out a t hS).right _ fun b y g ⟨k1, k2, k3⟩ => ⟨k1, k2, by simp only; omega⟩⟩
/-- A program that was certified apart, on an input that c makes. -/
theorem Ex.from {p : Prog Q R β} {x : α} (h : Ev E v x r c n) (h' : ∀ w, r x w → Ex E δ J w p r' c' n') :
    Ex E δ J v p r' (.comp c' c) (n + n' + 1) := by
  obtain ⟨u, k, h1, h2, h3⟩ := h.out
  exact ((h' u h2).after h1).mono (fun _ _ => id) (by omega)
/-! ## Tests under any instance

The instance is wrapped, so that search takes it from the term and does not put its own in that place. -/
instance Ex.diteAny {P : Prop} {d : PLift (Decidable P)} {b : ℕ} {p : P → Prog Q R β} {p' : ¬ P → Prog Q R β}
    {f : PLift P → Rep β} {f' : PLift (¬ P) → Rep β} [h : Ev E v P (sized b) c n]
    [h' : ∀ e : PLift P, Ex E δ J v (p e.down) (f e) c' n'] [h'' : ∀ e : PLift (¬ P), Ex E δ J v (p' e.down) (f' e) c'' n'']
    [e : Const f r₁] [e' : Const f' r₂] [j : Join r₁ r₂ r'] :
    Ex E δ J v (@_root_.dite _ P d.down p p') r' (.ite c c' c'') (n + max n' n'' + 1) := Ex.dite (h := h) (h' := h') (h'' := h'')
instance Ex.iteAny {P : Prop} {d : PLift (Decidable P)} {b : ℕ} {p p' : Prog Q R β} [h : Ev E v P (sized b) c n]
    [h' : Ex E δ J v p r₁ c' n'] [h'' : Ex E δ J v p' r₂ c'' n''] [j : Join r₁ r₂ r'] :
    Ex E δ J v (@_root_.ite _ P d.down p p') r' (.ite c c' c'') (n + max n' n'' + 1) := Ex.ite (h := h) (h' := h') (h'' := h'')
instance St.diteAny {P : Prop} {d : PLift (Decidable P)} {b : ℕ} {m : P → Steps ε σ R β} {m' : ¬ P → Steps ε σ R β}
    {f : PLift P → Rep β} {f' : PLift (¬ P) → Rep β} {g : PLift P → Rep σ} {g' : PLift (¬ P) → Rep σ}
    [h : Ev E v P (sized b) c n] [h' : ∀ e : PLift P, St E δ J Φ re v S (m e.down) (f e) (g e) c' n']
    [h'' : ∀ e : PLift (¬ P), St E δ J Φ re v S (m' e.down) (f' e) (g' e) c'' n''] [e : Const f r₁] [e' : Const f' r₂]
    [d₁ : Drop g S₁] [d₂ : Drop g' S₂] [j : Join r₁ r₂ r'] [j' : Join S₁ S₂ S'] :
    St E δ J Φ re v S (@_root_.dite _ P d.down m m') r' S' (.ite (.comp c .fst) c' c'') (n + 2 + max n' n'' + 1) :=
  St.dite (h := h) (h' := h') (h'' := h'')
instance St.iteAny {P : Prop} {d : PLift (Decidable P)} {b : ℕ} {m m' : Steps ε σ R β} [h : Ev E v P (sized b) c n]
    [h' : St E δ J Φ re v S m r₁ S₁ c' n'] [h'' : St E δ J Φ re v S m' r₂ S₂ c'' n''] [j : Join r₁ r₂ r'] [j' : Join S₁ S₂ S'] :
    St E δ J Φ re v S (@_root_.ite _ P d.down m m') r' S' (.ite (.comp c .fst) c' c'') (n + 2 + max n' n'' + 1) :=
  St.ite (h := h) (h' := h') (h'' := h'')
/-- A fall of the potential is no rise. -/
instance {K a b d : ℕ} : NoRise (K * (a - (b + d))) (K * (a - b)) := ⟨Nat.mul_le_mul_left _ (by omega)⟩
instance {K a b d : ℕ} : NoRise ((a - (b + d)) * K) ((a - b) * K) := ⟨Nat.mul_le_mul_right _ (by omega)⟩
end Cost
