import Rime.BoundSessions.Statement.IdentityForgers
import Rime.Proof.Identity.Carry
namespace Rime.BoundSessions.Identity
export Rime.Identity (alike_again carry)
end Rime.BoundSessions.Identity
namespace Rime.BoundSessions.Wide
export Rime.Wide (Ask Ask.Reply Ask.send)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Model.Identity
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen Rime.BoundSessions.Identity
variable {G : Setting} {T : Signer G}

def hedgeAsk (C : Whole.Coding T) : (x : Whole.Ask C) → Prog (Whole.Ask C) Whole.Ask.Reply x.Reply
  | .send (.away i (.ack gid _)) _ => .draw (unif Key) fun r => call (Whole.Ask.send (.away i (.ack gid r)) trivial)
  | .send (.away ..) _ => pure none
  | x => call x
def hedgeBare (C : Whole.Coding T) : (x : Wide.Ask (Wide.Bare C)) →
    Prog (Wide.Ask (Wide.Bare C)) (Wide.Ask.Reply Whole.Ask.Reply) (x.Reply Whole.Ask.Reply)
  | .send (.send (.away i (.ack gid _)) _) _ =>
      .draw (unif Key) fun r => call (Wide.Ask.send (Whole.Ask.send (.away i (.ack gid r)) trivial) nofun)
  | .send (.send (.away ..) _) _ => pure none
  | x => call x
def hedgePlain : (x : Wide.Ask (Wide.Plain (T := T))) →
    Prog (Wide.Ask (Wide.Plain (T := T))) (Wide.Ask.Reply (Call.Reply (T := T))) (x.Reply Call.Reply)
  | .send (.away i (.ack gid _)) _ => .draw (unif Key) fun r => call (Wide.Ask.send (Call.away i (.ack gid r)) nofun)
  | .send (.away ..) _ => pure none
  | x => call x

theorem sorted_hedged (C : Whole.Coding T) (whole) {B} (h : ∀ i, Alike (B i) ((B i).via (hedgeAsk C))) :
    Hedged ((Whole.toTyped C whole).run B) := fun i => by
  refine carry _ _ _ (fun _ => .refl _) (fun x s => ?_) (fun _ _ => .refl _) h i
  rcases x with (y | rho) | ⟨x, ok⟩
  · cases whole <;> exact .refl _
  · exact .refl _
  · cases x
    case away j x => cases x <;> first | exact alike_again _ _ | exact .refl _
    all_goals exact .refl _
theorem wide_hedged (C : Whole.Coding T) {B} (h : ∀ i, Alike (B i) ((B i).via (hedgeBare C))) (i) :
    Alike ((Wide.toWide C).run B i) (((Wide.toWide C).run B i).via hedgePlain) := by
  refine carry _ _ _ (fun _ => .refl _) (fun x s => ?_) (fun _ _ => .refl _) h i
  rcases x with p | ⟨(y | rho) | ⟨x, ok⟩, u⟩
  · exact .refl _
  · exact .refl _
  · exact (u rho rfl).elim
  · cases x
    case away j x => cases x <;> first | exact alike_again _ _ | exact .refl _
    all_goals exact .refl _
theorem mat_hedged {B} (h : ∀ i, Alike (B i) ((B i).via hedgePlain)) : Hedged ((Wide.toMat T).run B) := fun i => by
  refine carry _ _ _ (fun _ => .refl _) (fun x s => ?_) (fun _ _ => .refl _) h i
  rcases x with p | ⟨x, u⟩
  · exact .refl _
  · cases x
    case away j x => cases x <;> first | exact alike_again _ _ | exact .refl _
    all_goals exact .refl _
theorem rec_hedged {B : Attacker T} (h : Hedged B) : Hedged ((Whole.toRec T).run B) := fun i => by
  refine carry _ _ _ (fun _ => .refl _) (fun x s => ?_) (fun _ _ => .refl _) h i
  cases x
  case away j x => cases x <;> first | exact alike_again _ _ | exact .refl _
  all_goals exact .refl _
end Rime.BoundSessions.Model.Identity
