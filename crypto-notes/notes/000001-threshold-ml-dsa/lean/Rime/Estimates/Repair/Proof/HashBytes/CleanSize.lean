import Rime.Estimates.Proof.HashBytes.CleanSize
import Rime.Estimates.Repair.Proof.HashBytes.Base
import Rime.Estimates.Repair.Proof.HashBytes.OneSpec
noncomputable section
namespace Rime.Estimates.Repair.Whole
open Rime.Estimates.Whole
open Classical Finset Function Shared.Games Common Rime.Estimates.Repair.Encoding
export Rime.Estimates.Whole (flat_le_mem frame_lt wraps_le members_le cts_le)
theorem sizeFlags {ρ : Row} {W : World ρ.n} (hn : ρ.n ≤ 10) (hk : ρ.K ≤ 1000) (x : Masked.Point ρ W) (s : SizedFlags x)
    (h : ∀ gid mu S cms sealed, x = .session gid mu S cms sealed → mu.length = 64) : (inputFlags x).length < 2 ^ 64 := by
  cases x <;> refine frame_lt (by decide +kernel) (by simp) ?_ <;>
    simp only [List.forall_mem_cons, bytes_length, le16_length, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  case session => exact ⟨by omega, (h _ _ _ _ _ rfl).le.trans (by omega), by omega, members_le hn .., wraps_le (t := 1) (by omega) hk _⟩
  case challenges => exact ⟨by omega, cts_le hk s⟩
  all_goals omega
end Rime.Estimates.Repair.Whole
