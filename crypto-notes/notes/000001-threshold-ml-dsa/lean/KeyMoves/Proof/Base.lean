import KeyMoves.Statement.Claims
import Common.Tools.Prog

/-! # Evaluation of code: on any answers (`Can`), and on one table (`val`) -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {α β : Type}

/-- Some answers of the table lead to this result. -/
def TabCan : Tab T α → α → Prop
  | .ret a, b => a = b
  | .draw _ k, b => ∃ x, TabCan (k x) b
  | .ask _ k, b => ∃ v, TabCan (k v) b
def Can (c : Code T α) (a : α) : Prop := TabCan c.run (some a)
/-- The code draws nothing. -/
def Plain (c : Code T α) : Prop := NoDraw c.run

theorem tabVal_bind (t : Pos T → Val T) (p : Tab T α) (f : α → Tab T β) : tabVal t (p.bind f) = (tabVal t p).bind fun a => tabVal t (f a) := by
  induction p with
  | ret a => rfl
  | draw p k ih => rfl
  | ask z k ih => exact ih _
theorem tabCan_bind (p : Tab T α) (f : α → Tab T β) (b : β) : TabCan (p.bind f) b ↔ ∃ a, TabCan p a ∧ TabCan (f a) b := by
  induction p with
  | ret a => simp [Prog.bind, TabCan]
  | draw p k ih => simp only [Prog.bind, TabCan, ih]; constructor
                   · rintro ⟨x, a, h, h'⟩; exact ⟨a, ⟨x, h⟩, h'⟩
                   · rintro ⟨a, ⟨x, h⟩, h'⟩; exact ⟨x, a, h, h'⟩
  | ask z k ih => simp only [Prog.bind, TabCan, ih]; constructor
                  · rintro ⟨x, a, h, h'⟩; exact ⟨a, ⟨x, h⟩, h'⟩
                  · rintro ⟨a, ⟨x, h⟩, h'⟩; exact ⟨x, a, h, h'⟩
theorem TabCan.of_val {t : Pos T → Val T} {p : Tab T α} {a : α} (h : tabVal t p = some a) : TabCan p a := by
  induction p with
  | ret b => simpa [tabVal, TabCan] using h
  | draw p k ih => simp [tabVal] at h
  | ask z k ih => exact ⟨_, ih _ h⟩
theorem Can.of_val {t : Pos T → Val T} {c : Code T α} {a : α} (h : val t c = some a) : Can c a := by
  unfold val at h
  rcases e : tabVal t c.run with _ | _ | b <;> simp [e] at h
  subst h; exact TabCan.of_val e
theorem leaves_iff (P : α → Prop) (p : Tab T α) : Leaves P p ↔ ∀ a, TabCan p a → P a := by
  induction p with
  | ret a => simp [Leaves, TabCan]
  | draw p k ih => simp only [Leaves, TabCan, ih]; exact ⟨fun h a ⟨x, hx⟩ => h x a hx, fun h x a hx => h a ⟨x, hx⟩⟩
  | ask z k ih => simp only [Leaves, TabCan, ih]; exact ⟨fun h a ⟨x, hx⟩ => h x a hx, fun h x a hx => h a ⟨x, hx⟩⟩

section
variable (t : Pos T → Val T) (D : Design T)
theorem run_bind (c : Code T α) (f : α → Code T β) : (c >>= f).run = c.run.bind fun o => match o with | some a => (f a).run | none => .ret none := by
  show Prog.bind _ _ = _; congr 1
theorem run_orElse (c d : Code T α) : (c <|> d).run = c.run.bind fun o => match o with | some a => .ret (some a) | none => d.run := by
  show Prog.bind _ _ = _; congr 1; funext o; cases o <;> rfl

@[simp] theorem val_pure (a : α) : val t (pure a : Code T α) = some a := rfl
@[simp] theorem val_failure : val t (failure : Code T α) = none := rfl
@[simp] theorem val_bind (c : Code T α) (f : α → Code T β) : val t (c >>= f) = (val t c).bind fun a => val t (f a) := by
  simp only [val, run_bind, tabVal_bind]; rcases tabVal t c.run with _ | _ | a <;> rfl
@[simp] theorem val_map (f : α → β) (c : Code T α) : val t (f <$> c) = (val t c).map f := by
  rw [← bind_pure_comp, val_bind]; cases val t c <;> rfl
@[simp] theorem val_guard (p : Prop) [Decidable p] : val t (guard p : Code T Unit) = if p then some () else none := by
  unfold guard; split <;> rfl
@[simp] theorem val_some? (x : Option α) : val t (some? x : Code T α) = x := rfl
@[simp] theorem val_read (k : Key T) (w : Word T) : val t (read D k w) = some (t (some k, D.H w)) := rfl
@[simp] theorem val_readOwn (w : Word T) : val t (readOwn D w) = some (t (none, D.H w)) := rfl
@[simp] theorem val_ite (p : Prop) [Decidable p] (c d : Code T α) : val t (if p then c else d) = if p then val t c else val t d := by split <;> rfl
theorem val_orElse {c : Code T α} (h : Plain c) (d : Code T α) : val t (c <|> d) = (val t c).or (val t d) := by
  have : ∃ o, tabVal t c.run = some o := by
    unfold Plain at h; generalize c.run = p at h; induction p with
    | ret a => exact ⟨a, rfl⟩
    | draw => exact h.elim
    | ask z k ih => exact ih _ (h _)
  obtain ⟨o, e⟩ := this
  simp only [val, run_orElse, tabVal_bind, e]; cases o <;> rfl
/-- A list of steps that all succeed. -/
theorem val_mapM {X : Type} (l : List X) (g : X → Code T α) (f : X → α) (h : ∀ x ∈ l, val t (g x) = some (f x)) : val t (l.mapM g) = some (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, h a (by simp), ih fun x hx => h x (by simp [hx])]
theorem val_sumOver {X M : Type} [AddCommGroup M] (l : List X) (g : X → Code T M) (f : X → M) (h : ∀ x ∈ l, val t (g x) = some (f x)) :
    val t (sumOver l g) = some (l.map f).sum := by simp [sumOver, val_mapM t l g f h]

@[simp] theorem can_pure (a b : α) : Can (pure a : Code T α) b ↔ a = b := by
  show (some a = some b) ↔ _; simp
@[simp] theorem can_failure (b : α) : ¬ Can (failure : Code T α) b := by
  show ¬ (none = some b); simp
@[simp] theorem can_bind (c : Code T α) (f : α → Code T β) (b : β) : Can (c >>= f) b ↔ ∃ a, Can c a ∧ Can (f a) b := by
  simp only [Can, run_bind, tabCan_bind]; constructor
  · rintro ⟨_ | a, h, h'⟩
    · simp [TabCan] at h'
    · exact ⟨a, h, h'⟩
  · rintro ⟨a, h, h'⟩; exact ⟨some a, h, h'⟩
@[simp] theorem can_map (f : α → β) (c : Code T α) (b : β) : Can (f <$> c) b ↔ ∃ a, Can c a ∧ f a = b := by
  rw [← bind_pure_comp, can_bind]; simp
@[simp] theorem can_guard (p : Prop) [Decidable p] (u : Unit) : Can (guard p : Code T Unit) u ↔ p := by
  unfold guard; split <;> simp [*]
@[simp] theorem can_some? (x : Option α) (a : α) : Can (some? x : Code T α) a ↔ x = some a := Iff.rfl
@[simp] theorem can_read (k : Key T) (w : Word T) (v : Val T) : Can (read D k w) v := ⟨v, rfl⟩
theorem can_ite (p : Prop) [Decidable p] (c d : Code T α) (a : α) : Can (if p then c else d) a ↔ if p then Can c a else Can d a := by split <;> rfl
theorem can_orElse {c d : Code T α} {a : α} (h : Can (c <|> d) a) : Can c a ∨ Can d a := by
  simp only [Can, run_orElse, tabCan_bind] at h
  obtain ⟨_ | b, h, h'⟩ := h
  · exact .inr h'
  · simp only [TabCan, Option.some.injEq] at h'; subst h'; exact .inl h
theorem can_mapM {X : Type} {l : List X} {g : X → Code T α} {r : List α} (h : Can (l.mapM g) r) : List.Forall₂ (fun x a => Can (g x) a) l r := by
  induction l generalizing r with
  | nil => simp at h; subst h; exact .nil
  | cons a l ih => simp [List.mapM_cons] at h; obtain ⟨b, hb, r', hr, rfl⟩ := h; exact .cons hb (ih hr)
end

variable (D : Design T) (C : Picks T) (k : ℕ → T.V)
/-- The states of a course of the real world, the newest first. A refused act repeats the state. -/
inductive Trace : List (State T) → Prop
  | start : Trace [{}]
  | step {st tr x o st'} : Trace (st :: tr) → Can (step D C k x st) (o, st') → Trace (st' :: st :: tr)
  | stay {st tr} : Trace (st :: tr) → Trace (st :: st :: tr)
/-- The same on one table. -/
inductive TraceOn (t : Pos T → Val T) : List (State T) → Prop
  | start : TraceOn t [{}]
  | step {st tr x o st'} : TraceOn t (st :: tr) → val t (step D C k x st) = some (o, st') → TraceOn t (st' :: st :: tr)
  | stay {st tr} : TraceOn t (st :: tr) → TraceOn t (st :: st :: tr)
variable {D C k}
theorem TraceOn.trace {t tr} (h : TraceOn D C k t tr) : Trace D C k tr := by
  induction h with
  | start => exact .start
  | step _ h ih => exact .step ih (.of_val h)
  | stay _ ih => exact .stay ih

/-- The same for fixed keys. -/
theorem leaves_of_trace {P : State T → Prop} (h : ∀ st tr, Trace D C k (st :: tr) → P st) (A : Environment T Unit) :
    Leaves (fun r => P r.2) (A.serve (real D C k) {}) := by
  suffices ∀ st tr, Trace D C k (st :: tr) → Leaves (fun r => P r.2) (A.serve (real D C k) st) from this _ _ .start
  induction A with
  | ret a => exact fun st tr ht => h st tr ht
  | draw p f ih => exact fun st tr ht b => ih b st tr ht
  | ask x f ih =>
    intro st tr ht
    rw [leaves_iff]; intro r hr
    simp only [Prog.serve, tabCan_bind] at hr
    obtain ⟨a, ha, hr⟩ := hr
    have e : real D C k x st = (step D C k x st).run.bind fun r => .ret (r.elim (none, st) fun r => (some (r.1, r.2.logs), r.2)) := rfl
    rw [e, tabCan_bind] at ha
    obtain ⟨_ | ⟨o, st'⟩, h1, h2⟩ := ha <;> simp only [TabCan, Option.elim] at h2 <;> subst h2
    · exact (leaves_iff _ _).1 (ih _ st tr ht) r hr
    · exact (leaves_iff _ _).1 (ih _ st' (st :: tr) (.step ht h1)) r hr

end KeyMoves
