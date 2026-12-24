import LateApproval.Statement.Wire
import LateApproval.Proof.Gate.Two

/-! # Two rounds: the gate holds on messages -/
noncomputable section
namespace LateApproval.Two.Wire
open Common Common.KeyOnly Finset Function Classical
open MoulinTables.Two MoulinTables.Two.Wire
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {G : Gate p.toProfile}

theorem note_book (W : Desk R) (named) (B : Book p) (x : Call p) (r : x.Reply) : (W.note named B x r).1.book = B := by
  cases x <;> first | rfl | (cases r <;> rfl)
theorem move_held (x : Move R) (s : Desk R × Vault p) (h : Held G s.1.book) (w : ∀ y ∈ door.opens x, ¬ G.Waits y.1 y.2.1) :
    Leaves (fun r => Held (G.join (door.joins x r.1)) r.2.1.book) (move C C' Q key x s) := by
  obtain ⟨W, V⟩ := s
  cases x <;> simp only [move]
  case hash z => exact fun _ => h
  case commit j a =>
    split_ifs; swap; · exact h
    refine Ends.after (Ends.served (h.step C' (x := .commit a _) nofun) _ _) fun r e => ?_
    split_ifs; swap; · exact h
    exact Ends.seq _ fun _ => Ends.seq _ fun _ => e
  case «show» j n i k =>
    cases W.sentAt j n i with | none => exact h | some a => ?_
    refine Ends.seq _ fun _ => ?_
    split_ifs; swap; · exact h
    exact (Ends.map _ _).2 (Ends.served (h.step univ (x := .reclaim j n i) nofun) _ _)
  case call x named =>
    split_ifs; swap
    · show Held (G.join (Two.door.joins x x.refuse)) _
      rw [joins_none (refuse_unanswered x)]; exact h
    refine Ends.after (Ends.served (h.step C' (x := x) fun y e => w (y.1, y.2.1, y.2.2, none) (congrArg (Option.map _) e)) _ _) fun r e => ?_
    rw [← note_book W named r.1.2 x r.1.1] at e
    split
    · exact Ends.seq _ fun _ => Ends.fmap _ fun _ => e
    · exact e

theorem holds : Holds := fun p R C C' Q key _ A => by
  refine Ends.mono (P := fun r => Held r.1.2 r.2.1.book) ?_ fun _ h => h.kept
  unfold Clerk.played Door.gated
  refine door.keeps (I := fun G (s : Desk R × Vault p) => Held G s.1.book) (fun _ _ _ i => ?_) (fun a _ _ i => i.give a) (fun x _ s i w => ?_) A .first
  exacts [fun _ => i, move_held x s i w]

end LateApproval.Two.Wire
