import Rime.BoundSessions.Proof.Identity.Game.BaseCarry
import Rime.BoundSessions.Statement.Identity
import Rime.Proof.Identity.Game.Carry
namespace Rime.BoundSessions.Identity
export Rime.Identity (alike_again alike_of_eq carry via_id)
end Rime.BoundSessions.Identity
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Identity
export Rime.Model.Identity (step_kept)
end Rime.BoundSessions.Model.Identity
noncomputable section
namespace Rime.BoundSessions.Model.Identity
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen Rime.BoundSessions.Identity
open Rime.Model.Identity (step_kept)
open Rime.BoundSessions.Model.Identity (sorted_hedged wide_hedged mat_hedged rec_hedged)
variable {ρ : Row} {W : World ρ.n} {O : Type} {Rep : O → Type}

def hedgeSend : (y : O ⊕ Send ρ W) → Prog (O ⊕ Send ρ W) (Lower ρ W Rep) (Lower ρ W Rep y)
  | .inr (.ack i gid _) => .draw (unif Key) fun r => call (Sum.inr (Send.ack i gid r))
  | y => call y
theorem down_hedged (A) (i) : Alike ((down ρ W Rep).run A i) (((down ρ W Rep).run A i).via hedgeSend) := by
  refine carry _ call _ (fun _ => .refl _) (fun x s => ?_) (fun _ _ => .refl _) (fun i => alike_of_eq (via_id _).symm) i
  rcases x with o | y
  · exact step_kept _ ⟨rfl, fun _ => trivial⟩
  cases y
  case ack j gid => exact alike_again _ _
  case name p =>
    refine step_kept _ ?_
    simp only [down, relay]; split_ifs
    exacts [⟨rfl, fun _ => trivial⟩, trivial]
  all_goals exact step_kept _ ⟨rfl, fun _ => trivial⟩
theorem typed_hedged {B} (h : ∀ i, Alike (B i) ((B i).via (hedgeSend (ρ := ρ) (W := W)))) : Hedged (T := signer ρ W) ((toTyped ρ W).run B) :=
  fun i => by
  refine carry _ _ _ (fun _ => .refl _) (fun x s => ?_) (fun _ _ => .refl _) h i
  rcases x with o | y
  · exact .refl _
  · cases y <;> first | exact alike_again _ _ | exact .refl _
theorem bytes_hedged (C : Whole.Coding (signer ρ W)) (whole) {B} (h : ∀ i, Alike (B i) ((B i).via (hedgeSend (ρ := ρ) (W := W)))) (i) :
    Alike ((toBytes C whole).run B i) (((toBytes C whole).run B i).via (hedgeAsk C)) := by
  refine carry _ _ _ (fun _ => .refl _) (fun x s => ?_) (fun _ _ => .refl _) h i
  rcases x with o | y
  · exact .refl _
  · cases y <;> first | exact alike_again _ _ | exact .refl _
theorem both_hedged (C : Whole.Coding (signer ρ W)) {B} (h : ∀ i, Alike (B i) ((B i).via (hedgeSend (ρ := ρ) (W := W)))) (i) :
    Alike ((toBoth C).run B i) (((toBoth C).run B i).via (hedgeBare C)) := by
  refine carry _ _ _ (fun _ => .refl _) (fun x s => ?_) (fun _ _ => .refl _) h i
  rcases x with (o | o) | y
  · exact .refl _
  · exact .refl _
  · cases y <;> first | exact alike_again _ _ | exact .refl _
theorem faced : Faced := fun _ _ =>
  have two {B} (h : Hedged B) := And.intro h (rec_hedged h)
  ⟨fun A => two (typed_hedged (down_hedged A)), fun C => ⟨fun whole A => two (sorted_hedged C whole (bytes_hedged C whole (down_hedged A))),
    fun A => two (mat_hedged (wide_hedged C (both_hedged C (down_hedged A))))⟩⟩
end Rime.BoundSessions.Model.Identity
