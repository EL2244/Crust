import Refine.NunatakCores.Proof.Armed.Pass
/-! # The rules on items at the coordinator -/
namespace Refine.NunatakCores.Proof
open Armed

theorem staysArmed_holds : StaysArmed := fun c =>
  ⟨⟨by simp [Board.ids, Board.pending, Board.flights], by simp [Board.pending, Board.flights], by simp [Board.flights], by simp, by simp⟩,
    fun b T => ⟨fun f m s => (T.nonces.2 f (by simp only [Board.flights, List.mem_append, Option.mem_toList]; exact .inl m) (by omega)).1.ge,
      begin_spec T, resume_spec T, fun a => ⟨approve_spec T a, round_spec T a⟩, ask_spec T, fail_spec T, discard_spec,
      fun w n => ⟨Follows.trans (cleared_spec T).1 ⟨shed_spec (cleared_spec T).1.1 ((cleared_spec T).2.trans w) n, shed_ids n⟩, request_spec T n⟩,
      fun w hw => ⟨fun _ => fewer T rfl (List.Subperm.refl _) T.nonces.2 (fun _ e => by cases e; exact ⟨w, hw, rfl⟩) fun _ e => e,
        pass_spec T hw⟩⟩⟩

theorem spendsOnce_holds : SpendsOnce := ⟨fun _ _ mu _ T => (advance_spec T mu).2, carry_spec⟩

end Refine.NunatakCores.Proof
