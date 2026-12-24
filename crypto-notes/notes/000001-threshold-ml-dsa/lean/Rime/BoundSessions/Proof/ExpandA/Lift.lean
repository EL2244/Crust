import Rime.BoundSessions.Proof.ExpandA.Shape
import Rime.BoundSessions.Proof.HashBytes.Lift
open Rime.Whole
noncomputable section
namespace Rime.BoundSessions.Wide
export Rime.Wide (Ask Ask.Reply Ask.isOra)
open Classical Function Shared.Games Shared.GamesRime Common Quantum
open Rime.BoundSessions.Whole (Coding)
open Rime.Whole (moved movedTree moved_shadow moved_caps moved_plain)
variable {G : Setting} {T : Signer G} (C : Whole.Coding T)
theorem sort_plain (y : Bytes) : Plain (T := T) (.ora (C.sort y)) := fun _ e => by
  unfold Whole.Coding.sort at e; split_ifs at e with h _
  · have := h.choose_spec.1; injection e with e; rw [e] at this; exact this
  all_goals cases e
def point : Ask (Bare C) → Ask (Plain (T := T))
  | .x p => .x p | .send (.hash (.o y)) _ => .send (.ora (C.sort y)) (sort_plain C y)
  | .send (.hash (.a rho)) h => (h rho rfl).elim | .send (.send x h) _ => .send x fun _ e => by subst e; exact h
def backTo : (x : Ask (Bare C)) → (point C x).Reply Call.Reply → x.Reply Whole.Ask.Reply
  | .x _, a => a | .send (.hash (.o _)) _, a => C.fill _ a 0 | .send (.hash (.a rho)) h, _ => (h rho rfl).elim
  | .send (.send ..) _, a => a
theorem point_ora (x : Ask (Bare C)) : mark (point C x) = Ask.isOra Whole.Ask.isOra x := by
  rcases x with p | ⟨(y | rho) | ⟨x, ok⟩, h⟩
  · rfl
  · rfl
  · exact (h rho rfl).elim
  · cases x <;> first | rfl | exact ok.elim
theorem run_wide (A : Both C) (i) : (toWide C).run A i = Whole.moved (point C) (backTo C) (A i) := by
  have (p : Prog (Ask (Bare C)) (Ask.Reply Whole.Ask.Reply) (Forgery G)) (U) : Prod.fst <$> (p.serve (toWide C).host () >>= fun r =>
      (toWide C).last r.1 r.2).serve (keeps (toWide C).ν) U = Whole.moved (point C) (backTo C) p := by
    induction p with
    | ret a => rfl
    | draw p k ih => exact congrArg _ (funext ih)
    | ask x k ih =>
      rcases x with p | ⟨(y | rho) | x, h⟩
      case send.hash.a => exact (h rho rfl).elim
      all_goals exact congrArg _ (funext fun r => ih _)
  exact this _ _
theorem lifts : Lifts := fun G T C => ⟨point C, backTo C, run_wide C, fun A =>
  ⟨funext fun i => (moved_shadow ..).trans (run_wide C A.shadow i).symm, fun q d h => ⟨fun c => ⟨c.1, fun i =>
    moved_caps _ _ (point_ora C) (fun f => moved_plain _ _ (point_ora C) f) _ (c.2 i)⟩, fun enc code e e' c => ⟨c.1, fun i =>
    moved_caps _ _ (point_ora C) (fun f ⟨x, o, hf⟩ => ⟨point C x, (point_ora C x).trans o, by
      subst hf
      rcases x with p | ⟨(y | rho) | x, u⟩
      · exact congrArg _ (funext fun a => congrArg _ (e' p a))
      · exact congrArg _ (funext fun a => congrArg _ (e y u a))
      · exact (u rho rfl).elim
      · cases o⟩) _ (c.2 i)⟩⟩⟩⟩
end Rime.BoundSessions.Wide
