import MoulinMajority.Proof.Packed.LinkBPlaced
import MoulinMajority.Witness.PackedOnBytes.Spec
open MoulinMajority.Packed
noncomputable section
namespace MoulinMajority.ByteMove.PkWit
open Classical Finset Function MoulinMajority MoulinMajority.Byte
variable {G : Setup}

theorem hub_piece (t : Task G) (j : Party G) (n : ℕ) (given : Bool → Party G → Vals) :
    hubPiece t j n given = (givenParts t j n (given · j)).flatten := by
  rw [hubPiece, givenParts, List.flatMap_def]
theorem placed : Placed := fun _ t j n given b e => by rw [hub_piece]; exact placed_given t j n _ b e

theorem fields_packed {l : Link G} {S : Finset (Party G)} {key : KeyInfo} {K k w : ℕ} (e : l.task = .batch S key ⟨K, k + 1, w⟩)
    (h0 : l.attempts = 0) : closes l = (decide (l.n = 17) && decide (l.party ∉ holders l.task true)) := by
  rw [closes, Link.fields, if_pos h0, e]
  generalize l.n = n
  rcases lt_or_ge n 18 with lt | ge
  · interval_cases n <;> simp [Task.rounds, Task.slots, h0]
  · rw [List.getD_eq_default _ _ (by simpa [Task.rounds] using ge)]
    simp; omega
theorem closes_iff (G : Setup) (l : Link G) (hk : l.task.slots ≠ 0) (h0 : l.attempts = 0) : closes l ↔ l.n = 17 ∧ l.party ∉ l.task.signers := by
  obtain ⟨S, key, K, k, w, e⟩ : ∃ S key K k w, l.task = .batch S key ⟨K, k + 1, w⟩ := by
    rcases h : l.task with _ | ⟨S, key, ⟨K, _ | k, w⟩⟩ | _ <;> simp [Task.slots, h] at hk
    exact ⟨S, key, K, k, w, rfl⟩
  rw [fields_packed e h0, holders, if_pos rfl]
  simp [Finset.mem_sort]
theorem put_closes : Closes := fun G l hk h0 c b => by
  rw [show decide (¬ (l.n = 17 ∧ l.party ∉ l.task.signers)) = !closes l by
    rw [decide_not, Bool.not_inj_iff]; exact (Bool.eq_iff_iff.2 ((closes_iff G l hk h0).trans decide_eq_true_iff.symm)).symm]; rfl
end MoulinMajority.ByteMove.PkWit
