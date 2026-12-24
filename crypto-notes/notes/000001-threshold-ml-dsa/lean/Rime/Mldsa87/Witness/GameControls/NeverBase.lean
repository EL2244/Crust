import Rime.Mldsa87.Proof.HashBytes.Rare
import Rime.Mldsa87.Witness.GameControlsStatement
open Common.Hop Rime.Mldsa87.MaskedForm.Model
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Controls
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Whole
variable {ρ : Row} {W : World ρ.n}
theorem session_all (g a y) (s : Store ρ W) : session .all g a y s = Model.session g a y s := by
  cases y with
  | offer => rfl
  | commit => rfl
  | reveal u S cms sum ctx M =>
    rw [session, Model.session]; cases s.committed u
    · rfl
    · simp only [Rules.all, if_true, forall_true_left]
  | sign u sd => rw [session]; exact id_map _
theorem copies : Copies := fun ρ W x => funext fun y => funext fun s => by
  cases y with
  | request m y => simp only [answer, Model.answer, session_all]; rfl
  | _ => rfl
theorem answer_keeps (r x) (y : Move ρ W) (s : Model.State ρ W) : Leaves (fun o => s.processes <+: o.2.processes ∧
    ((∀ m q, y ≠ .request m q) → o.2.kept = s.kept)) (answer r x y s) := by
  have k : s.processes <+: s.processes := List.prefix_rfl
  cases y with
  | name p => show _ ∧ _; dsimp only; split <;> exact ⟨k, fun _ => rfl⟩
  | start i =>
    simp only [answer, Model.answer]; split
    · exact leaves_if (leaves_after fun _ => ⟨k, fun _ => rfl⟩) ⟨k, fun _ => rfl⟩
    · exact ⟨k, fun _ => rfl⟩
  | deliver m c =>
    simp only [answer, Model.answer]; split
    · exact leaves_after fun _ => ⟨k, fun _ => rfl⟩
    · exact ⟨k, fun _ => rfl⟩
  | recover i c =>
    simp only [answer, Model.answer]; split
    · exact leaves_if (leaves_after fun _ => ⟨List.prefix_append .., fun _ => rfl⟩) ⟨k, fun _ => rfl⟩
    · exact ⟨k, fun _ => rfl⟩
  | ack i gid =>
    simp only [answer, Model.answer]
    exact leaves_if (leaves_after fun _ => leaves_map _ fun _ => ⟨k, fun _ => rfl⟩) ⟨k, fun _ => rfl⟩
  | request m y =>
    simp only [answer]; split
    · exact leaves_map _ fun _ => ⟨k, fun n => (n _ _ rfl).elim⟩
    · exact ⟨k, fun _ => rfl⟩
end Rime.Mldsa87.MaskedForm.Witness.Controls
