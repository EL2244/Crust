import Refine.MoulinHelped.Attempts.Statement
open MoulinHelped
/-! # Only a request that the code takes adds to the list of opened phases -/
noncomputable section
namespace Refine.MoulinHelped.Attempts
open Rust hiding le
open _root_.MoulinHelped Refine.Helped Classical Shared.Games Moulin.Proof Common Aeneas.Std moulin_majority
variable {G : Setup} {β : Type} (k : Kit G) (X : Tables) (w : Helped.World G)

theorem after_signed (r : Result β) (f : β → Option Bytes × Helped.World G) {P : List (Session G × Bytes) → Prop} (h0 : P w.signed)
    (h : ∀ x, P (f x).2.signed) : P (w.after r f).2.signed := by
  unfold World.after; split
  exacts [h _, h0]
theorem committee_signed (ρ y) : (w.register k ρ y).2.signed = w.signed := by
  unfold World.register; split
  · exact after_signed w _ _ (P := (· = w.signed)) rfl fun x => by cases x <;> rfl
  · rfl
theorem start_signed (j task u) : (w.start k X j task u).2.signed = w.signed := by
  unfold World.start; dsimp only
  repeat' split
  all_goals first | rfl | exact after_signed w _ _ (P := (· = w.signed)) rfl fun x => by rcases x with ⟨_, _⟩ | _ <;> rfl
theorem round_signed (c e id y u) : (w.round X c e id y u).2.signed = w.signed := by
  unfold World.round; dsimp only
  repeat' split
  all_goals first | rfl | refine after_signed w _ _ (P := (· = w.signed)) rfl fun x => ?_
  all_goals first
    | (rcases x with _ | _ <;> rfl)
    | (rcases x with ⟨(_ | _) | _, _⟩ <;> rfl)
    | (rcases x with ⟨(_ | ⟨_ | _, _⟩) | _, _⟩ <;> rfl)
    | (rcases x with ⟨(_ | _) | _, _, _⟩ <;> rfl)
theorem reply_signed (c y u) : (w.reply X c y u).2.signed = w.signed := by
  unfold World.reply
  split
  · rfl
  dsimp only
  split
  · rfl
  split <;> exact round_signed X w ..
theorem stop_signed (c) : (w.stop X c).2.signed = w.signed := by
  unfold World.stop
  repeat' split
  all_goals first | rfl | exact after_signed w _ _ (P := (· = w.signed)) rfl fun _ => rfl
theorem sign_signed (c request) : (w.sign X c request).2.signed = w.signed ∨
    ∃ e, w.sessions[c]? = some e ∧ (w.sign X c request).2.signed = (e, request) :: w.signed := by
  unfold World.sign; dsimp only
  split
  · next h =>
    split
    all_goals
      refine after_signed w _ _ (P := fun l => l = w.signed ∨ ∃ e, w.sessions[c]? = some e ∧ l = (e, request) :: w.signed) (.inl rfl) fun x => ?_
      rcases x with ⟨⟨_, _⟩ | _, _⟩
      exacts [.inr ⟨_, h, rfl⟩, .inl rfl]
  · exact .inl rfl
theorem move_signed (u x) : (World.move k X u x w).2.signed = w.signed ∨
    ∃ c request e, x = .sign c request ∧ w.sessions[c]? = some e ∧ (World.move k X u x w).2.signed = (e, request) :: w.signed := by
  cases x with
  | ora | fn => exact .inl rfl
  | committee => exact .inl (committee_signed k w ..)
  | start => simp only [World.move]; split; exacts [.inl (start_signed k X _ ..), .inl rfl]
  | reply => simp only [World.move]; split; exacts [.inl (reply_signed X w ..), .inl rfl]
  | stop => exact .inl (stop_signed X w _)
  | sign c request =>
    simp only [World.move]; split
    exacts [(sign_signed X w c request).imp_right fun ⟨e, a, b⟩ => ⟨c, request, e, rfl, a, b⟩, .inl rfl]
theorem inPhases_le (u x) : inPhases w ≤ inPhases (World.move k X u x w).2 := by
  unfold inPhases
  rcases move_signed k X w u x with h | ⟨_, _, _, -, -, h⟩ <;> rw [h]
  simp
end Refine.MoulinHelped.Attempts
