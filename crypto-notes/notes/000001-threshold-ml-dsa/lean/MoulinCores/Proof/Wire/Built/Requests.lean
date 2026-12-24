import MoulinCores.Statement.Wire.Built
import MoulinCores.Proof.Wire.Ends.Facts

/-! # Only a proposal changes the list of requests -/
noncomputable section
namespace MoulinCores.Wire
open Common Common.KeyOnly Finset Function Classical First.Ends
variable {p : Profile}

theorem step_requests (C : Finset p.Party) (N : Counts) (x : Call p) (B : Book p) :
    Outer.Ends (fun o => o.2.requests = proposed B.requests x) (Book.step C N x B) := by
  cases x with
  | key => simp only [Book.step, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, ends_vault]; exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | propose r => exact rfl
  | drop j z => simp only [Book.step, Outer.Ends.pure_iff]; split <;> rfl
  | restart j => exact rfl
  | act n x =>
    simp only [Book.step]
    split
    swap
    · exact rfl
    cases x with
    | join | fail | pass | spoil =>
      simp only [Book.act, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    | nonce | kit | block | start | enter | round | showBlock | showDither =>
      simp only [Book.act, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, ends_vault]
      exact ⟨fun _ _ => rfl, fun _ => rfl⟩
    | top =>
      simp only [Book.act, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, ends_vault]
      exact ⟨fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl⟩
    | hear =>
      simp only [Book.act]
      split
      · simp only [challengeOf, digest, Outer.Ends.seq_iff, ends_hash, Outer.Ends.pure_iff]
        intro _ _ _ o
        split_ifs <;> rfl
      · exact rfl
    | «open» =>
      simp only [Book.act]
      split
      · simp only [ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, Outer.Ends.seq_iff, ends_vault]
        exact ⟨fun _ _ => ⟨fun _ _ _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩
      · exact rfl
    | tell =>
      simp only [Book.act]
      split
      · simp only [Outer.Ends.pure_iff]
        split_ifs <;> rfl
      · exact rfl
    | release =>
      simp only [Book.act]
      split
      · simp only [ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, Outer.Ends.seq_iff, ends_vault]
        refine ⟨fun c => ⟨fun _ t => ?_, fun _ => rfl⟩, fun _ => rfl⟩
        show Book.requests _ = _
        split_ifs <;> rfl
      · exact rfl
    | ask =>
      simp only [Book.act]
      split
      · simp only [ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, ends_vault]
        exact ⟨fun _ _ => rfl, fun _ => rfl⟩
      · exact rfl
    | close => exact rfl

end MoulinCores.Wire
