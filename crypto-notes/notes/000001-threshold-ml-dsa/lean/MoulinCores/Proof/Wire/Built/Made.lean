import MoulinCores.Statement.Wire.Built
import MoulinCores.Proof.Wire.Ends.Facts

/-! # An item is made as a new item of its batch -/
noncomputable section
namespace MoulinCores.Wire
open Common Common.KeyOnly Finset Function Classical First.Ends
variable {p : Profile}

def MadeBy (B B' : Book p) : Prop := B'.made = B.made ∨ ∃ n r y, B.At n r ∧ r.New n y ∧ B'.made = insert y B.made
theorem step_made (C : Finset p.Party) (N : Counts) (x : Call p) (B : Book p) :
    Outer.Ends (fun o => MadeBy B o.2) (Book.step C N x B) := by
  cases x with
  | key => simp only [Book.step, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, ends_vault]; exact ⟨fun _ => Or.inl rfl, fun _ _ => Or.inl rfl⟩
  | propose r => exact Or.inl rfl
  | drop j z => simp only [Book.step, Outer.Ends.pure_iff]; split <;> exact Or.inl rfl
  | restart j => exact Or.inl rfl
  | act n x =>
    simp only [Book.step]
    split
    swap
    · exact Or.inl rfl
    rename_i k r _ hr
    cases x with
    | join | fail | pass | spoil =>
      simp only [Book.act, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff]
      exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
    | nonce | kit | block =>
      simp only [Book.act, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, ends_vault]
      exact ⟨fun c _ => Or.inr ⟨n, r, _, hr, c.2.1, rfl⟩, fun _ => Or.inl rfl⟩
    | start | enter | round | showBlock | showDither =>
      simp only [Book.act, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, ends_vault]
      exact ⟨fun _ _ => Or.inl rfl, fun _ => Or.inl rfl⟩
    | top =>
      simp only [Book.act, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, ends_vault]
      exact ⟨fun _ => ⟨fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl⟩, fun _ => Or.inl rfl⟩
    | hear =>
      simp only [Book.act]
      split
      · simp only [challengeOf, digest, Outer.Ends.seq_iff, ends_hash, Outer.Ends.pure_iff]
        intro _ _ _ o
        split_ifs <;> exact Or.inl rfl
      · exact Or.inl rfl
    | «open» =>
      simp only [Book.act]
      split
      · simp only [ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, Outer.Ends.seq_iff, ends_vault]
        exact ⟨fun _ _ => ⟨fun _ _ _ => Or.inl rfl, fun _ => Or.inl rfl⟩, fun _ => Or.inl rfl⟩
      · exact Or.inl rfl
    | tell =>
      simp only [Book.act]
      split
      · simp only [Outer.Ends.pure_iff]
        split_ifs <;> exact Or.inl rfl
      · exact Or.inl rfl
    | release =>
      simp only [Book.act]
      split
      · simp only [ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, Outer.Ends.seq_iff, ends_vault]
        refine ⟨fun c => ⟨fun _ t => ?_, fun _ => Or.inl rfl⟩, fun _ => Or.inl rfl⟩
        show MadeBy _ _
        split_ifs <;> exact Or.inl rfl
      · exact Or.inl rfl
    | ask =>
      simp only [Book.act]
      split
      · simp only [ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, ends_vault]
        exact ⟨fun _ _ => Or.inl rfl, fun _ => Or.inl rfl⟩
      · exact Or.inl rfl
    | close => exact Or.inl rfl

end MoulinCores.Wire
