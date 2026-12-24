import Refine.MoulinMajority.Join.SettleEval
open MoulinMajority
noncomputable section
namespace Refine.Moulin
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α β γ : Type} {Q : Type} {R : Q → Type}

theorem ev_bind (ans : (q : Q) → R q) (p : Prog Q R α) (f : α → Prog Q R β) :
    Tables.valueOf ans (p >>= f) = Tables.valueOf ans (f (Tables.valueOf ans p)) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask q k ih => exact ih _
theorem ev_pure' (ans : (q : Q) → R q) (a : α) : Tables.valueOf ans (pure a : Prog Q R α) = a := rfl
theorem ev_map' (ans : (q : Q) → R q) (p : Prog Q R α) (f : α → β) : Tables.valueOf ans (f <$> p) = f (Tables.valueOf ans p) := by
  rw [map_eq_pure_bind, ev_bind]; rfl

theorem settle_noDraw (e : ℕ) (F : PostCommit G (Option ReadyBatch)) (s : State G) : NoDraw (State.settle realHooks e F s) := by
  induction F generalizing s with
  | done b => exact .ret _
  | fail => exact .ret _
  | send m k _ =>
    simp only [State.settle]
    cases s.runs[e]? with
    | none => exact .ret _
    | some a => exact .ret _
  | ask x k ih =>
    simp only [State.settle]
    cases s.runs[e]? with
    | none => exact .ret _
    | some a => exact (serve_noDraw s a x).bind fun y => ih _ _

theorem serve_runs (X : Tables) (s : State G) (a : OnlineRun G) (x : Ask) :
    (Tables.valueOf X.ora (s.serve a x)).2.runs = s.runs := by
  cases x <;> simp only [State.serve, ev_map', ev_pure']

def lateHead (X : Tables) (a : OnlineRun G) : PostCommit G γ → State G → PostCommit G γ × State G
  | .ask x k, s => let y := Tables.valueOf X.ora (s.serve a x); lateHead X a (k y.1) y.2
  | F, s => (F, s)

theorem settle_head (X : Tables) (e : ℕ) (a : OnlineRun G) (F : PostCommit G (Option ReadyBatch)) (s : State G) (ha : s.runs[e]? = some a) :
    Tables.valueOf X.ora (State.settle realHooks e F s) =
      Tables.valueOf X.ora (State.settle realHooks e (lateHead X a F s).1 (lateHead X a F s).2) := by
  induction F generalizing s with
  | done b => rfl
  | fail => rfl
  | send m k _ => rfl
  | ask x k ih =>
    simp only [State.settle, ha, Option.elim, lateHead]
    rw [ev_bind]
    exact ih _ _ (by show (Tables.valueOf X.ora (s.serve a x)).2.runs[e]? = some a; rw [serve_runs]; exact ha)
end Refine.Moulin
