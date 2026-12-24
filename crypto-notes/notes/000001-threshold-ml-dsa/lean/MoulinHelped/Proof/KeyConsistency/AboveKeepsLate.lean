import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Proof.Packed.Base
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

def State.addKeep (ψ : ℕ → Party G → OutputShares) (s : State G) : State G :=
  { s with runs := s.runs.map fun a => { a with own := (a.own.1, a.own.2 + ψ a.own.1 a.party) } }

variable (ψ : ℕ → Party G → OutputShares)

def State.Calm (s : State G) (c : ℕ) : Prop := ∀ a ∈ s.runs[c]?, ψ a.own.1 a.party = 0

theorem Fast.Key.map_modify_at {α : Type} {f g : α → α} (l : List α) (i : ℕ) (h : ∀ a ∈ l[i]?, f (g a) = g (f a)) :
    (l.map g).modify i f = (l.modify i f).map g := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simpa [List.modify] using h
    | succ i => simpa [List.modify] using ih i (by simpa using h)
namespace Key.KP

theorem addKeep_get (s : State G) (c : ℕ) : (s.addKeep ψ).runs[c]? =
    (s.runs[c]?).map fun a => { a with own := (a.own.1, a.own.2 + ψ a.own.1 a.party) } := by
  simp [State.addKeep]

theorem addKeep_get_calm {s : State G} {c : ℕ} (h : s.Calm ψ c) : (s.addKeep ψ).runs[c]? = s.runs[c]? := by
  rw [addKeep_get]
  cases e : s.runs[c]? with
  | none => rfl
  | some a => simp [h a e]

theorem serve_addKeep (s : State G) (a : OnlineRun G) (x : Ask) :
    (s.addKeep ψ).serve a x = (fun r => (r.1, r.2.addKeep ψ)) <$> s.serve a x := by
  cases x <;> simp [State.serve, State.addKeep]

theorem settle_addKeep (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) (h : s.Calm ψ c) :
    State.settle realHooks c p (s.addKeep ψ) = (fun r => (r.1, r.2.addKeep ψ)) <$> State.settle realHooks c p s := by
  induction p generalizing s with
  | done b =>
    simp [State.settle, State.addKeep]
    rw [Fast.Key.map_modify_at _ _ fun a ha => by simp [OnlineRun.ready, h a ha]]
    cases e : s.runs[c]? with
    | none => rfl
    | some a => simp [h a e]
  | fail => simp [State.settle]
  | send f k ih =>
    cases e : s.runs[c]? with
    | none => simp [State.settle, addKeep_get_calm ψ h, e]
    | some a =>
      have ha : ψ a.own.1 a.party = 0 := h a e
      simp [State.settle, e, realHooks, State.addKeep, List.map_set, ha, Run.send]
  | ask x k ih =>
    cases e : s.runs[c]? with
    | none => simp [State.settle, addKeep_get_calm ψ h, e]
    | some a =>
      simp only [State.settle, addKeep_get_calm ψ h, e, Option.elim, realHooks, id, serve_addKeep, map_eq_pure_bind,
        LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
      cases x <;> simp only [State.serve, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind] <;>
        first | (congr 1; funext r; exact ih _ _ h) | (refine (ih _ _ ?_).trans (map_eq_pure_bind _ _); exact h)
end Key.KP
end MoulinHelped
