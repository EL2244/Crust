import Rime.Counted.Kept.Numbers
import Rime.Counted.Kept.Proof.Ratio
import Rime.Counted.Proof.Rows
namespace Rime.Counted.Kept.Numbers
open Rime
variable {ρ : Row} {i j k : ℕ}
theorem step_of (h : 20 * (table ρ i (220 + 70 * j + 0) + table ρ i (220 + 70 * j + 1) * 21 + table ρ i (220 + 70 * j + 2) * 149600) ≤ (k - 10) * 148000) :
    Step ρ i j k := fun _ hm => (Nat.mul_le_mul_left 20 (takes_le hm)).trans h
theorem end_of (h : Good (table ρ i) j ((k - 10) * 148000)) : End ρ i j k := fun _ hm _ hr p => h.ends hm hr p
theorem rows_hold : Rows := by
  refine ⟨Counted.Numbers.rows_hold, fun ρ h => ⟨fun i hi => ⟨?_, step_of ?_, end_of ?_⟩, fun i hi => step_of ?_, step_of ?_, step_of ?_, end_of ?_, end_of ?_⟩,
    fun ρ h r hr e => ⟨end_of ?_, end_of ?_, end_of ?_⟩⟩
  iterate 4 revert i ρ; decide +kernel
  iterate 4 revert ρ; decide +kernel
  all_goals revert r ρ; decide +kernel
end Rime.Counted.Kept.Numbers
