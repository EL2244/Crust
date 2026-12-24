import Rime.Estimates.Repair.Model.Hedged
import Rime.Estimates.Repair.Statement.Forgery
import Rime.Proof.Identity.Game.Carry
open Rime.Estimates.Repair.Identity
noncomputable section
namespace Rime.Estimates.Repair.Model
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Identity (carry beside alike_of_eq alike_again via_id)
open Rime.Keygen (asks_bind)
open Rime.Model.Identity (step_kept)
variable {ρ : Row} {W : World ρ.n} {O : Type} {Rep : O → Type}
def hedgeSend : (y : O ⊕ Send ρ W) → Prog (O ⊕ Send ρ W) (Lower ρ W Rep) (Lower ρ W Rep y)
  | .inr (.ack i gid _) => .draw (unif Key) fun r => call (Sum.inr (Send.ack i gid r))
  | y => call y
theorem down_hedged (A) (i) : Alike ((down ρ W Rep).run A i) (((down ρ W Rep).run A i).via hedgeSend) := by
  refine carry _ call _ (fun _ => .refl _) (fun x s => ?_) (fun _ _ => .refl _) (fun i => alike_of_eq (via_id _).symm) i
  have f (m s) : Rime.Keygen.Asks (fun y => Identity.beside (V := Nothing) (hedgeSend (Rep := Rep)) y = call y)
      (fresh (ρ := ρ) (W := W) (Rep := Rep) m s) :=
    ⟨rfl, fun _ => trivial⟩
  rcases x with o | (p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | ⟨hd, salt⟩ | ⟨hd, S, cms, sum, ctx, msg⟩ | ⟨hd, sd⟩ | ⟨hd, want⟩⟩ |
    _ | _ | _ | _)
  case inr.ack => exact alike_again _ _
  all_goals refine step_kept _ ?_
  · exact ⟨rfl, fun _ => trivial⟩
  · simp only [down, relay]; split_ifs
    exacts [⟨rfl, fun _ => trivial⟩, trivial]
  · exact ⟨rfl, fun _ => trivial⟩
  · exact ⟨rfl, fun _ => trivial⟩
  · exact ⟨rfl, fun _ => trivial⟩
  · exact f ..
  · simp only [down, relay]; split
    · exact asks_bind ⟨rfl, fun _ => trivial⟩ fun | some _ => asks_bind (f ..) fun _ => trivial | none => trivial
    · trivial
  iterate 3
    · simp only [down, relay]; split
      exacts [⟨rfl, fun _ => trivial⟩, trivial]
  · exact ⟨rfl, fun _ => trivial⟩
  · simp only [down, relay]; split_ifs
    exacts [trivial, ⟨rfl, fun _ => trivial⟩]
  · simp only [down, relay]; split_ifs
    exacts [⟨rfl, fun _ => trivial⟩, trivial]
  · exact ⟨rfl, fun _ => trivial⟩
theorem typed_hedged (A : Player (typed (signer ρ W))) : Hedged (inTyped A) := fun i => by
  refine carry _ _ _ (fun _ => .refl _) (fun x s => ?_) (fun _ _ => .refl _) (down_hedged A) i
  rcases x with o | y
  · exact .refl _
  · cases y <;> first | exact alike_again _ _ | exact .refl _
theorem both_hedged {C : Whole.Coding (signer ρ W)} (A : Player (both C)) : HedgedBoth (inBoth A) := fun i => by
  refine carry _ _ _ (fun _ => .refl _) (fun x s => ?_) (fun _ _ => .refl _) (down_hedged A) i
  rcases x with (o | o) | y
  · exact .refl _
  · exact .refl _
  · cases y <;> first | exact alike_again _ _ | exact .refl _
end Rime.Estimates.Repair.Model
