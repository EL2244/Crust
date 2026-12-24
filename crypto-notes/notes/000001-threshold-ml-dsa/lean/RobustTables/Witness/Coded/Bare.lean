import RobustTables.Statement.Coded.Codes

/-! # Bare calls lose nothing -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Firm

/-- **The named points beside a call are never read, and the ideal Commit is refused.** In each state a call has the same code with any named points, and the ideal Commit gets the
refusal and changes nothing. That the moves of centres are not read is not shown here. -/
theorem bare_calls {p : Profile} {X : Firm p} (C C' : Finset p.Party) (Q : ℕ) (key : Key) (s : X.State) (n : Option Item → Named X.R) :
    (∀ x : Call p, Firm.move C C' Q key (.late (.call x n)) s = Firm.move C C' Q key (.late (.call x fun _ => {})) s) ∧
    ∀ a y, Firm.move C C' Q key (.late (.call (.commit a y) n)) s = pure ((none, none), s) := by
  obtain ⟨F, W, V⟩ := s
  refine ⟨fun x => ?_, fun a y => ?_⟩
  · have note (h : ∀ j y, x ≠ .hold j y) (D : X.Core) (B : Book p) (r : x.Reply) : D.note n B x r = D.note (fun _ => {}) B x r := by
      cases x with
      | hold j y => exact absurd rfl (h j y)
      | list j l => cases r <;> rfl
      | step => cases r <;> rfl
      | _ => rfl
    cases x with
    | hold j y => rfl
    | _ => simp only [Firm.move, Firm.step, note nofun, Front.note]
  · simp only [Firm.move, Firm.step, Desk.Admits, false_and, if_false, Front.note, Call.refuse]
    rfl

end RobustTables.Witness
