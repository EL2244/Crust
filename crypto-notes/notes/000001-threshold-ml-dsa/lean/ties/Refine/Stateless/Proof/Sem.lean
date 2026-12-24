import Refine.Stateless.Statement.Relay
import Common.Tools.Prog
/-! # Running the moves of Statement.Relay against a host

A host answers the model's asks with a state of its own. sem runs a move from the relay's notes and the host's state, and its
simp lemmas take the programs apart. With a host that draws nothing, such as the model's respond, a run returns at once. -/
noncomputable section
namespace Refine.Stateless.Code
open Common _root_.Stateless.Sessions
open nunatak_stateless (Abort)

variable {Q σ α β : Type} {R : Q → Type} (h : (x : Ask) → σ → Prog Q R (x.Reply × σ))
/-- The run of a move from the notes N and the host's state b. -/
def sem (prog : Run α) (N : Notes) (b : σ) : Prog Q R ((Except (Option Abort) α × Notes) × σ) := (prog.run.run N).serve h b
/-- The host of a function, which draws and calls nothing. -/
def pureHost (f : (x : Ask) → σ → x.Reply × σ) (x : Ask) (b : σ) : Prog Q R (x.Reply × σ) := pure (f x b)

variable (N : Notes) (b : σ)
@[simp] theorem sem_pure (a : α) : sem h (pure a) N b = pure ((.ok a, N), b) := rfl
@[simp] theorem sem_throw (e : Option Abort) : sem h (throw e : Run α) N b = pure ((.error e, N), b) := rfl
@[simp] theorem sem_throw' (e : Option Abort) : sem h (MonadExcept.throw e : Run α) N b = pure ((.error e, N), b) := rfl
@[simp] theorem sem_get : sem h (get : Run Notes) N b = pure ((.ok N, N), b) := rfl
@[simp] theorem sem_set (N' : Notes) : sem h (set N' : Run PUnit) N b = pure ((.ok ⟨⟩, N'), b) := rfl
@[simp] theorem sem_modify (f : Notes → Notes) : sem h (modify f : Run PUnit) N b = pure ((.ok ⟨⟩, f N), b) := rfl
@[simp] theorem sem_bind (x : Run α) (f : α → Run β) : sem h (x >>= f) N b = sem h x N b >>= fun r =>
    match r.1.1 with
    | .ok a => sem h (f a) r.1.2 r.2
    | .error e => pure ((.error e, r.1.2), r.2) := by
  unfold sem
  rw [ex_bind, serve_seq]
  congr 1; funext r; rcases r with ⟨⟨_ | _, _⟩, _⟩ <;> rfl
@[simp] theorem sem_map (f : α → β) (x : Run α) : sem h (f <$> x) N b = sem h (x >>= fun a => pure (f a)) N b := by
  rw [bind_pure_comp]
@[simp] theorem sem_tryCatch (x : Run α) (f : Option Abort → Run α) : sem h (tryCatch x f) N b = sem h x N b >>= fun r =>
    match r.1.1 with
    | .ok a => pure ((.ok a, r.1.2), r.2)
    | .error e => sem h (f e) r.1.2 r.2 := by
  unfold sem
  show Prog.serve h ((x.run.run N) >>= _) b = _
  rw [serve_seq]
  congr 1; funext r; rcases r with ⟨⟨_ | _, _⟩, _⟩ <;> rfl
@[simp] theorem sem_ite (c : Prop) [Decidable c] (x y : Run α) :
    sem h (if c then x else y) N b = if c then sem h x N b else sem h y N b := by split <;> rfl
@[simp] theorem sem_dite (c : Prop) [Decidable c] (x : c → Run α) (y : ¬ c → Run α) :
    sem h (if hc : c then x hc else y hc) N b = if hc : c then sem h (x hc) N b else sem h (y hc) N b := by split <;> rfl
@[simp] theorem sem_ask (x : Ask) : sem h (ask x) N b = h x b >>= fun r => pure ((.ok r.1, N), r.2) := rfl
@[simp] theorem sem_need (e : Option Abort) (x : Run (Option α)) : sem h (need e x) N b = sem h x N b >>= fun r =>
    match r.1.1 with
    | .ok (some a) => pure ((.ok a, r.1.2), r.2)
    | .ok none => pure ((.error e, r.1.2), r.2)
    | .error e' => pure ((.error e', r.1.2), r.2) := by
  unfold need
  rw [sem_bind]
  congr 1; funext r; rcases r with ⟨⟨_ | _ | _, _⟩, _⟩ <;> rfl
@[simp] theorem sem_pureHost (f : (x : Ask) → σ → x.Reply × σ) (x : Ask) :
    sem (pureHost (Q := Q) (R := R) f) (ask x) N b = pure ((.ok (f x b).1, N), (f x b).2) := rfl

/-- A program that returns at once: its first part returns at once. -/
theorem bind_eq_pure {x : Prog Q R α} {f : α → Prog Q R β} {c : β} (e : x >>= f = pure c) :
    ∃ a, x = pure a ∧ f a = pure c := by
  cases x with
  | ret a => exact ⟨a, rfl, e⟩
  | draw p k => cases e
  | ask y k => cases e
theorem pure_inj {a c : α} : (pure a : Prog Q R α) = pure c ↔ a = c := ⟨fun e => by cases e; rfl, fun e => e ▸ rfl⟩
theorem sem_bind_ok {x : Run α} {f : α → Run β} {a N₁ b₁} (e : sem h x N b = pure ((.ok a, N₁), b₁)) :
    sem h (x >>= f) N b = sem h (f a) N₁ b₁ := by rw [sem_bind, e]; rfl
theorem sem_bind_error {x : Run α} {f : α → Run β} {a N₁ b₁} (e : sem h x N b = pure ((.error a, N₁), b₁)) :
    sem h (x >>= f) N b = pure ((.error a, N₁), b₁) := by rw [sem_bind, e]; rfl
/-- A run of a sequence, taken apart. -/
theorem sem_bind_cases {x : Run α} {f : α → Run β} {e N' b'} (E : sem h (x >>= f) N b = pure ((e, N'), b')) :
    (∃ a N₁ b₁, sem h x N b = pure ((.ok a, N₁), b₁) ∧ sem h (f a) N₁ b₁ = pure ((e, N'), b')) ∨
    ∃ a, e = .error a ∧ sem h x N b = pure ((.error a, N'), b') := by
  rw [sem_bind] at E
  obtain ⟨⟨⟨r, N₁⟩, b₁⟩, e₁, e₂⟩ := bind_eq_pure E
  cases r with
  | ok a => exact .inl ⟨a, N₁, b₁, e₁, e₂⟩
  | error a => cases e₂; exact .inr ⟨a, rfl, e₁⟩
theorem sem_mapM_nil (f : α → Run β) : sem h (([] : List α).mapM f) N b = pure ((.ok [], N), b) := rfl
theorem sem_mapM_cons (f : α → Run β) (a : α) (l : List α) :
    sem h ((a :: l).mapM f) N b = sem h (f a >>= fun c => l.mapM f >>= fun m => pure (c :: m)) N b := by
  rw [List.mapM_cons]
theorem sem_forM_nil (f : α → Run PUnit) : sem h (([] : List α).forM f) N b = pure ((.ok ⟨⟩, N), b) := rfl
theorem sem_forM_cons (f : α → Run PUnit) (a : α) (l : List α) :
    sem h ((a :: l).forM f) N b = sem h (f a >>= fun _ => l.forM f) N b := rfl

end Refine.Stateless.Code
