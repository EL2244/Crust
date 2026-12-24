import MoulinHelped.Proof.Game.Field.Small
import MoulinHelped.Proof.Packed.SizeForms
noncomputable section
namespace MoulinHelped.Packed
open Classical Finset
variable {G : Setup} (t : Task G)

theorem zeroed_late {n : ℕ} (h : 12 ≤ n) : zeroed t n = 0 := by
  unfold zeroed
  rw [List.getD_eq_default]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
  omega

end MoulinHelped.Packed
