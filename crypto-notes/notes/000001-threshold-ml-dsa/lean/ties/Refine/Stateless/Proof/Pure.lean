import Refine.Stateless.Proof.Sem
/-! # The relay draws nothing, and a forgery stays noted

Against a host that is a function of its state, every move of Statement.Relay returns at once, whatever the notes and the
state, and notes that mark a forgery still mark it after the move. -/
noncomputable section
namespace Refine.Stateless.Code
open Common _root_.Stateless _root_.Stateless.Sessions Classical
open nunatak_stateless (Abort)

variable {σ α β : Type} (f : (x : Ask) → σ → x.Reply × σ)
/-- A run that returns at once from all notes and states, and keeps the mark of a forgery. -/
structure Ret (P : Run α) : Prop where
  out : ∀ (N : Notes) (b : σ), ∃ r, sem (Q := Empty) (R := fun _ => Unit) (pureHost f) P N b = pure r ∧
    (N.forged = true → r.1.2.forged = true)
variable {f}
theorem Ret.pure (a : α) : Ret f (Pure.pure a : Run α) := ⟨fun N b => ⟨_, sem_pure _ N b a, id⟩⟩
theorem Ret.throw (e : Option Abort) : Ret f (MonadExcept.throw e : Run α) := ⟨fun N b => ⟨_, sem_throw' _ N b e, id⟩⟩
theorem Ret.get : Ret f (MonadState.get : Run Notes) := ⟨fun N b => ⟨_, sem_get _ N b, id⟩⟩
theorem Ret.set {N' : Notes} (h : N'.forged = true) : Ret f (MonadStateOf.set N' : Run PUnit) :=
  ⟨fun N b => ⟨_, sem_set _ N b N', fun _ => h⟩⟩
theorem Ret.modify {g : Notes → Notes} (h : ∀ N, N.forged = true → (g N).forged = true) : Ret f (_root_.modify g : Run PUnit) :=
  ⟨fun N b => ⟨_, sem_modify _ N b g, h N⟩⟩
theorem Ret.ask (x : Ask) : Ret f (Code.ask x) := ⟨fun N b => ⟨_, sem_pureHost N b f x, id⟩⟩
theorem Ret.bind {x : Run α} {g : α → Run β} (hx : Ret f x) (hg : ∀ a, Ret f (g a)) : Ret f (x >>= g) := ⟨fun N b => by
  obtain ⟨⟨⟨r, N₁⟩, b₁⟩, e, k⟩ := hx.out N b
  rw [sem_bind, e]
  cases r with
  | ok a => obtain ⟨r', e', k'⟩ := (hg a).out N₁ b₁; exact ⟨r', e', k' ∘ k⟩
  | error a => exact ⟨_, rfl, k⟩⟩
theorem Ret.map {x : Run α} (g : α → β) (hx : Ret f x) : Ret f (g <$> x) := by
  rw [← bind_pure_comp]; exact hx.bind fun a => .pure _
theorem Ret.tryCatch {x : Run α} {g : Option Abort → Run α} (hx : Ret f x) (hg : ∀ e, Ret f (g e)) :
    Ret f (MonadExcept.tryCatch x g) := ⟨fun N b => by
  obtain ⟨⟨⟨r, N₁⟩, b₁⟩, e, k⟩ := hx.out N b
  rw [sem_tryCatch, e]
  cases r with
  | ok a => exact ⟨_, rfl, k⟩
  | error a => obtain ⟨r', e', k'⟩ := (hg a).out N₁ b₁; exact ⟨r', e', k' ∘ k⟩⟩
theorem Ret.ite {c : Prop} {d : Decidable c} {x y : Run α} (hx : Ret f x) (hy : Ret f y) : Ret f (@ite _ c d x y) := by
  split <;> assumption
theorem Ret.elim {γ : Type} (o : Option γ) {x : Run α} {g : γ → Run α} (hx : Ret f x) (hg : ∀ c, Ret f (g c)) :
    Ret f (o.elim x g) := by cases o; exacts [hx, hg _]
theorem Ret.need (e : Option Abort) {x : Run (Option α)} (hx : Ret f x) : Ret f (Code.need e x) :=
  hx.bind fun o => .elim o (.throw _) .pure
theorem Ret.mapM {g : α → Run β} (hg : ∀ a, Ret f (g a)) : ∀ l : List α, Ret f (l.mapM g)
  | [] => .pure _
  | a :: l => by rw [List.mapM_cons]; exact (hg a).bind fun _ => (Ret.mapM hg l).bind fun _ => .pure _
theorem Ret.forM {g : α → Run PUnit} (hg : ∀ a, Ret f (g a)) : ∀ l : List α, Ret f (l.forM g)
  | [] => .pure _
  | a :: l => (hg a).bind fun _ => Ret.forM hg l

section Moves
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable (a : Rho × Mat) (t : Vec 6 Fq) (J : Party) (n : Named) (Z : Seals)
theorem ret_reports (s : Listing) (e : Party) (fs : List Told) : Ret f (reports a t Z s e fs) := by
  unfold reports
  repeat' first
    | with_reducible exact Ret.pure _ | with_reducible exact Ret.throw _ | with_reducible exact Ret.get
    | with_reducible exact Ret.ask _ | exact Ret.set rfl | (with_reducible refine Ret.modify ?_; exact fun _ h => h)
    | with_reducible refine Ret.bind ?_ fun _ => ?_ | with_reducible refine Ret.tryCatch ?_ fun _ => ?_
    | with_reducible refine Ret.need _ ?_ | with_reducible refine Ret.mapM (fun _ => ?_) _
    | with_reducible refine Ret.forM (fun _ => ?_) _ | with_reducible refine Ret.map _ ?_
    | with_reducible refine Ret.elim _ ?_ fun _ => ?_ | with_reducible refine Ret.ite ?_ ?_ | split | dsimp only
theorem ret_takes (s : Listing) (e : Party) (l : List Offered) : Ret f (takes a t J Z s e l) := by
  unfold takes
  repeat' first
    | with_reducible exact Ret.pure _ | with_reducible exact Ret.throw _ | with_reducible exact Ret.get
    | with_reducible exact Ret.ask _ | exact Ret.set rfl | (with_reducible refine Ret.modify ?_; exact fun _ h => h)
    | with_reducible refine Ret.bind ?_ fun _ => ?_ | with_reducible refine Ret.tryCatch ?_ fun _ => ?_
    | with_reducible refine Ret.need _ ?_ | with_reducible refine Ret.mapM (fun _ => ?_) _
    | with_reducible refine Ret.forM (fun _ => ?_) _ | with_reducible refine Ret.map _ ?_
    | with_reducible refine Ret.elim _ ?_ fun _ => ?_ | with_reducible refine Ret.ite ?_ ?_ | split | dsimp only
theorem ret_judge (p : Passed) (W : Party) (r : Reading) (shown : Claims) (last : List Entry → Run Unit)
    (hl : ∀ l, Ret f (last l)) : Ret f (judge a t J n p W r shown last) := by
  unfold judge
  repeat' first
    | with_reducible exact Ret.pure _ | with_reducible exact Ret.throw _ | with_reducible exact Ret.get
    | with_reducible exact Ret.ask _ | exact Ret.set rfl | (with_reducible refine Ret.modify ?_; exact fun _ h => h) | exact hl _
    | with_reducible refine Ret.bind ?_ fun _ => ?_ | with_reducible refine Ret.tryCatch ?_ fun _ => ?_
    | with_reducible refine Ret.need _ ?_ | with_reducible refine Ret.mapM (fun _ => ?_) _
    | with_reducible refine Ret.forM (fun _ => ?_) _ | with_reducible refine Ret.map _ ?_
    | with_reducible refine Ret.elim _ ?_ fun _ => ?_ | with_reducible refine Ret.ite ?_ ?_ | split | dsimp only
theorem ret_heard6 (p : Passed) (m6 : Bytes) : Ret f (heard6 a t J n p m6) := by
  unfold heard6
  repeat' first
    | with_reducible exact Ret.pure _ | with_reducible exact Ret.throw _ | with_reducible exact Ret.get
    | with_reducible exact Ret.ask _ | exact Ret.set rfl | (with_reducible refine Ret.modify ?_; exact fun _ h => h)
    | with_reducible refine Ret.bind ?_ fun _ => ?_ | with_reducible refine Ret.tryCatch ?_ fun _ => ?_
    | with_reducible refine Ret.need _ ?_ | with_reducible refine Ret.mapM (fun _ => ?_) _
    | with_reducible refine Ret.forM (fun _ => ?_) _ | with_reducible refine Ret.map _ ?_
    | with_reducible refine Ret.elim _ ?_ fun _ => ?_ | with_reducible refine Ret.ite ?_ ?_ | split | dsimp only
theorem ret_seven (p : Passed) (m6 : Bytes) : Ret f (seven a t J n p m6) := by
  unfold seven
  repeat' first
    | with_reducible exact Ret.pure _ | with_reducible exact Ret.throw _ | with_reducible exact Ret.get
    | with_reducible exact Ret.ask _ | exact Ret.set rfl | (with_reducible refine Ret.modify ?_; exact fun _ h => h)
    | with_reducible apply ret_heard6 | with_reducible refine ret_judge _ _ _ _ _ _ _ _ _ fun _ => ?_
    | with_reducible refine Ret.bind ?_ fun _ => ?_ | with_reducible refine Ret.tryCatch ?_ fun _ => ?_
    | with_reducible refine Ret.need _ ?_ | with_reducible refine Ret.mapM (fun _ => ?_) _
    | with_reducible refine Ret.forM (fun _ => ?_) _ | with_reducible refine Ret.map _ ?_
    | with_reducible refine Ret.elim _ ?_ fun _ => ?_ | with_reducible refine Ret.ite ?_ ?_ | split | dsimp only
theorem ret_eight (p : Passed) (m7 : Bytes) : Ret f (eight a t J n p m7) := by
  unfold eight
  repeat' first
    | with_reducible exact Ret.pure _ | with_reducible exact Ret.throw _ | with_reducible exact Ret.get
    | with_reducible exact Ret.ask _ | exact Ret.set rfl | (with_reducible refine Ret.modify ?_; exact fun _ h => h)
    | with_reducible apply ret_seven | with_reducible refine ret_judge _ _ _ _ _ _ _ _ _ fun _ => ?_
    | with_reducible refine Ret.bind ?_ fun _ => ?_ | with_reducible refine Ret.tryCatch ?_ fun _ => ?_
    | with_reducible refine Ret.need _ ?_ | with_reducible refine Ret.mapM (fun _ => ?_) _
    | with_reducible refine Ret.forM (fun _ => ?_) _ | with_reducible refine Ret.map _ ?_
    | with_reducible refine Ret.elim _ ?_ fun _ => ?_ | with_reducible refine Ret.ite ?_ ?_ | split | dsimp only
theorem ret_passedAt (k : ℕ) (speaks : Session → Party) : Ret f (passedAt J k speaks) := by
  unfold passedAt
  repeat' first
    | with_reducible exact Ret.pure _ | with_reducible exact Ret.throw _ | with_reducible exact Ret.get
    | with_reducible exact Ret.ask _ | exact Ret.set rfl | (with_reducible refine Ret.modify ?_; exact fun _ h => h)
    | with_reducible refine Ret.bind ?_ fun _ => ?_ | with_reducible refine Ret.tryCatch ?_ fun _ => ?_
    | with_reducible refine Ret.need _ ?_ | with_reducible refine Ret.mapM (fun _ => ?_) _
    | with_reducible refine Ret.forM (fun _ => ?_) _ | with_reducible refine Ret.map _ ?_
    | with_reducible refine Ret.elim _ ?_ fun _ => ?_ | with_reducible refine Ret.ite ?_ ?_ | split | dsimp only
theorem ret_answer (m : Move) : Ret f (answer a t J n Z m) := by
  cases m <;> unfold answer <;> dsimp only
  all_goals repeat' first
    | with_reducible exact Ret.pure _ | with_reducible exact Ret.throw _ | with_reducible exact Ret.get
    | with_reducible exact Ret.ask _ | exact Ret.set rfl | (with_reducible refine Ret.modify ?_; exact fun _ h => h)
    | with_reducible apply ret_passedAt | with_reducible apply ret_reports | with_reducible apply ret_takes
    | with_reducible apply ret_heard6 | with_reducible apply ret_seven | with_reducible apply ret_eight
    | with_reducible refine ret_judge _ _ _ _ _ _ _ _ _ fun _ => ?_
    | with_reducible refine Ret.bind ?_ fun _ => ?_ | with_reducible refine Ret.tryCatch ?_ fun _ => ?_
    | with_reducible refine Ret.need _ ?_ | with_reducible refine Ret.mapM (fun _ => ?_) _
    | with_reducible refine Ret.forM (fun _ => ?_) _ | with_reducible refine Ret.map _ ?_
    | with_reducible refine Ret.elim _ ?_ fun _ => ?_ | with_reducible refine Ret.ite ?_ ?_ | split | dsimp only
end Moves

end Refine.Stateless.Code
