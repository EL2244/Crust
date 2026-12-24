import Graupel.Adaptive.Keygen.Witness.ByRunsSpec
import Graupel.Adaptive.Keygen.Witness.ManyRoundsAll
import Graupel.Adaptive.Keygen.Proof.Rounds.Lays
/-! # Many key generations with secret tags: the witnesses -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds.ByRuns.Control
open Classical Finset Function Common Common.Threshold
open Rounds (Calm)
set_option exponentiation.threshold 600
variable {T N : ℕ} {J : Rounds.Joint N} {E : Evaluator} {F : Primitives E}
section
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} {G : Q → Prop} {G' : Q' → Prop}
theorem calm_via {p : Prog Q R α} {f : (x : Q) → Prog Q' R' (R x)} (e : Calm G (fun _ => True) p) (k : ∀ x, G x → Calm G' (fun _ => True) (f x)) :
    Calm G' (fun _ => True) (p.via f) := by
  induction p with
  | ret a => trivial
  | draw l g ih => exact fun b => ih b (e b)
  | ask x g ih => exact .bind (k x e.1) fun r => ih r (e.2 r)
theorem calm_all (p : Prog Q R α) : Calm (fun _ => True) (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l g ih => exact ih
  | ask x g ih => exact ⟨trivial, ih⟩
theorem calm_fold {f : α → β → Prog Q R α} (e : ∀ a b, Calm G (fun _ => True) (f a b)) (l : List β) (a) : Calm G (fun _ => True) (l.foldlM f a) := by
  induction l generalizing a with
  | nil => trivial
  | cons b l ih => rw [List.foldlM_cons]; exact .bind (e a b) ih
end
def Blind (x : Rounds.Move T J F) : Prop := ∀ z, x ≠ .look z
def Blind' (x : Move T J F) : Prop := ∀ z, x ≠ .early (.look z)
theorem narrowed_eq {A : Adversary T J F} (e : ∀ s, Calm Blind' (fun _ => True) (A s)) : narrowed T J F (fun _ => False) A = A := funext fun s => by
  have e := e s
  unfold narrowed
  generalize (∅ : Finset Party) = C
  generalize A s = X at e ⊢
  induction X generalizing C with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b C (e b))
  | ask x k ih =>
    rcases x with _ | i | _ | (_ | _ | _ | _ | _ | _ | t | _ | _)
    case early.look => exact absurd rfl (e.1 t)
    case early.reply j i r x t l =>
      have yes : Fitting T J F (fun _ => False) C (.early (.reply j i r x t l)) := fun _ _ _ => id
      simp only [Prog.serve, if_pos yes]
      exact congrArg (Prog.ask _) (funext fun r => ih r _ (e.2 r))
    all_goals exact congrArg (Prog.ask _) (funext fun r => ih r _ (e.2 r))
theorem one (x : Rounds.Move T J F) (e : Blind x) : Calm Blind (fun _ => True) (Rounds.Control.move T J F x) := ⟨e, fun _ => trivial⟩
theorem blind_replying (S z i) : Calm Blind (fun _ => True) (Rounds.Control.replying T J F S z i) :=
  .bind (.elim trivial fun _ => .bind (.each fun _ => one _ nofun) fun _ => one _ nofun) fun _ => .bind (.each fun _ => .ite
    (.bind (fun _ => trivial) fun _ => .bind (.elim trivial fun _ => one _ nofun) fun _ => trivial) (.map (one _ nofun) fun _ => trivial)) fun _ => trivial
theorem blind_forging (when ι msg s) : Calm Blind (fun _ => True) (Rounds.Control.forging T J F when ι msg s) :=
  .bind (.bind (.each fun _ => one _ nofun) fun _ => .map (.each fun _ => .map (one _ nofun) fun _ => trivial) fun _ => trivial) fun _ =>
    .bind (calm_fold (blind_replying _) ..) fun _ =>
    .bind (.map (.each fun _ => .ite trivial (.bind (one _ nofun) fun _ => .bind (one _ nofun) fun _ => trivial)) fun _ => trivial) fun _ =>
    .bind (calm_fold (blind_replying _) ..) fun _ => .bind (.each fun _ => one _ nofun) fun _ =>
      calm_via (calm_all _) fun x _ => by cases x; exacts [one _ nofun, trivial]
theorem won : Won := fun T N J E F c n Q when msg h1 h2 h3 h4 h5 h6 h7 => by
  rw [narrowed_eq (A := ManyRounds.Control.embedded T J F _ _) fun s => .map (calm_via (blind_forging when 21 msg s) fun x e => ?_) fun _ => trivial]
  · exact ManyRounds.Control.claims.1 T N J E F c n Q when msg h1 h2 h3 h4 h5 h6 h7
  rcases x with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | t | _ | _
  case look => exact absurd rfl (e t)
  all_goals exact ⟨nofun, fun _ => trivial⟩
theorem refused : Refused := fun T N J E F z f s => by
  have no : ¬ Fitting T J F (fun _ => False) ∅ (.early (.look z)) := by simp [Fitting]
  show Prod.fst <$> Prog.serve _ (.ask _ _) _ = _
  simp only [Prog.serve, if_neg no]
  rfl
theorem claims : Claims := ⟨won, refused⟩
end Graupel.Adaptive.Keygen.ManyRounds.ByRuns.Control
