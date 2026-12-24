import MoulinMajority.Proof.Packed.FindRunDeal
import MoulinMajority.Witness.PackedControls.WalkPlan
noncomputable section
namespace MoulinMajority.Packed.Ablation.Walk
variable {G : Setup}

theorem gvAlike_text (t : Task G) : GvAlike (textGives t) := fun h h' n b hn hf =>
  (readsAlike G t h h' n b b hn (fun _ i _ => by rw [hf 1 (by omega) (by omega)])
    (fun _ => by rw [hf 2 (by omega) (by omega)]) fun _ _ => ⟨rfl, rfl⟩).2
end MoulinMajority.Packed.Ablation.Walk
