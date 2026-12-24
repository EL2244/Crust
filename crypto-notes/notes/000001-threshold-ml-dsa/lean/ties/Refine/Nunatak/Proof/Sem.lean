import Refine.Nunatak.Statement.Party
import Common.Tools.Prog
/-! # Running the programs of Statement.Wire against a host -/
noncomputable section
namespace Refine.Nunatak
open Common _root_.Nunatak _root_.Nunatak.Protocol Wire Classical
open nunatak (Abort)

abbrev MState := Protocol.State etaMac
/-- A host for the model's asks. -/
abbrev Host := (x : world.Q ⊕ Protocol.Ask etaMac) → MState → world.Prog (Two world.R Protocol.Ask.Reply x × MState)
/-- The run of a program from the notes N and the state st. -/
def sem {α : Type} (h : Host) (prog : Run α) (N : Notes) (st : MState) : world.Prog ((Except Abort α × Notes) × MState) :=
  (prog.run.run N).serve h st

variable {α β : Type} (h : Host) (N : Notes) (st : MState)
theorem yields_iff (K : Keys) (prog : Run α) e N' st' :
    Yields K prog N st e N' st' ↔ sem (alone K) prog N st = pure ((e, N'), st') := Iff.rfl
@[simp] theorem sem_pure (a : α) : sem h (pure a) N st = pure ((.ok a, N), st) := rfl
@[simp] theorem sem_throw (e : Abort) : sem h (throw e : Run α) N st = pure ((.error e, N), st) := rfl
@[simp] theorem sem_throw' (e : Abort) : sem h (MonadExcept.throw e : Run α) N st = pure ((.error e, N), st) := rfl
@[simp] theorem sem_get : sem h (get : Run Notes) N st = pure ((.ok N, N), st) := rfl
@[simp] theorem sem_set (N' : Notes) : sem h (set N' : Run PUnit) N st = pure ((.ok ⟨⟩, N'), st) := rfl
@[simp] theorem sem_modify (f : Notes → Notes) : sem h (modify f : Run PUnit) N st = pure ((.ok ⟨⟩, f N), st) := rfl
@[simp] theorem sem_bind (x : Run α) (f : α → Run β) : sem h (x >>= f) N st = sem h x N st >>= fun r =>
    match r.1.1 with
    | .ok a => sem h (f a) r.1.2 r.2
    | .error e => pure ((.error e, r.1.2), r.2) := by
  unfold sem
  rw [ex_bind, serve_seq]
  congr 1; funext r; rcases r with ⟨⟨_ | _, _⟩, _⟩ <;> rfl
@[simp] theorem sem_map (f : α → β) (x : Run α) : sem h (f <$> x) N st = sem h (x >>= fun a => pure (f a)) N st := by
  rw [bind_pure_comp]
@[simp] theorem sem_tryCatch (x : Run α) (f : Abort → Run α) : sem h (tryCatch x f) N st = sem h x N st >>= fun r =>
    match r.1.1 with
    | .ok a => pure ((.ok a, r.1.2), r.2)
    | .error e => sem h (f e) r.1.2 r.2 := by
  unfold sem
  show Prog.serve h ((x.run.run N) >>= _) st = _
  rw [serve_seq]
  congr 1; funext r; rcases r with ⟨⟨_ | _, _⟩, _⟩ <;> rfl
@[simp] theorem sem_ite (c : Prop) [Decidable c] (x y : Run α) :
    sem h (if c then x else y) N st = if c then sem h x N st else sem h y N st := by split <;> rfl
@[simp] theorem sem_ask (x : Protocol.Ask etaMac) :
    sem h (ask x) N st = h (.inr x) st >>= fun r => pure ((.ok r.1, N), r.2) := rfl
@[simp] theorem sem_liftExcept (e : Except Abort α) : sem h (liftExcept e) N st = pure ((e, N), st) := by cases e <;> rfl
@[simp] theorem sem_me (p : Party) : sem h (me p) N st = pure ((.ok (N.party p), N), st) := rfl
@[simp] theorem sem_change (p : Party) (f : Note → Note) :
    sem h (change p f) N st = pure ((.ok (), { N with party := Function.update N.party p (f (N.party p)) }), st) := rfl
@[simp] theorem sem_index (p : Party) (t : ℕ) :
    sem h (index p t) N st = pure ((.ok (N.names.attempt ((N.party p).id t)), N), st) := rfl

/-- A program that returns at once: its first part returns at once. -/
theorem bind_eq_pure {Q : Type} {R : Q → Type} {x : Prog Q R α} {f : α → Prog Q R β} {b : β} (e : x >>= f = pure b) :
    ∃ a, x = pure a ∧ f a = pure b := by
  cases x with
  | ret a => exact ⟨a, rfl, e⟩
  | draw p k => cases e
  | ask y k => cases e
theorem pure_inj {Q : Type} {R : Q → Type} {a b : α} : (pure a : Prog Q R α) = pure b ↔ a = b :=
  ⟨fun e => by cases e; rfl, fun e => e ▸ rfl⟩
theorem sem_bind_ok {x : Run α} {f : α → Run β} {a N₁ st₁} (e : sem h x N st = pure ((.ok a, N₁), st₁)) :
    sem h (x >>= f) N st = sem h (f a) N₁ st₁ := by rw [sem_bind, e]; rfl
theorem sem_bind_error {x : Run α} {f : α → Run β} {a N₁ st₁} (e : sem h x N st = pure ((.error a, N₁), st₁)) :
    sem h (x >>= f) N st = pure ((.error a, N₁), st₁) := by rw [sem_bind, e]; rfl
/-- A run of a sequence, taken apart. -/
theorem sem_bind_cases {x : Run α} {f : α → Run β} {e N' st'} (E : sem h (x >>= f) N st = pure ((e, N'), st')) :
    (∃ a N₁ st₁, sem h x N st = pure ((.ok a, N₁), st₁) ∧ sem h (f a) N₁ st₁ = pure ((e, N'), st')) ∨
    ∃ a, e = .error a ∧ sem h x N st = pure ((.error a, N'), st') := by
  rw [sem_bind] at E
  obtain ⟨⟨⟨r, N₁⟩, st₁⟩, e₁, e₂⟩ := bind_eq_pure E
  cases r with
  | ok a => exact .inl ⟨a, N₁, st₁, e₁, e₂⟩
  | error a => cases e₂; exact .inr ⟨a, rfl, e₁⟩
theorem sem_mapM_nil (f : α → Run β) : sem h (([] : List α).mapM f) N st = pure ((.ok [], N), st) := rfl
theorem sem_mapM_cons (f : α → Run β) (a : α) (l : List α) :
    sem h ((a :: l).mapM f) N st = sem h (f a >>= fun b => l.mapM f >>= fun m => pure (b :: m)) N st := by
  rw [List.mapM_cons]
theorem sem_mapM_concat (f : α → Run β) (l : List α) (a : α) :
    sem h ((l ++ [a]).mapM f) N st = sem h (l.mapM f >>= fun m => f a >>= fun b => pure (m ++ [b])) N st := by
  simp only [List.mapM_append, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]

end Refine.Nunatak
