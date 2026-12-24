import Common.Smoothing.Good.W7127x1391
import Common.Smoothing.Good.W9182x1193
import Common.Smoothing.Good.W9716x1050
import Moulin.Proof.Lines.Chain.GateMat
open Common.Smoothing Moulin.Proof.Lines.Test
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Met
theorem matrices_any {f : ℕ × ℕ} (hf : f ∈ [(9182, 1193), (9716, 1050), (7127, 1391)]) (h : ∀ c, Kit.floors c = f) :
    Chain.Matrices := matrices_of fun cls => by
  unfold Chain.floors; rw [h]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> simp only [Nat.cast_ofNat]
  exacts [chance_of_ratio _ _ _ good_9182_1193, chance_of_ratio _ _ _ good_9716_1050,
    chance_of_ratio _ _ _ good_7127_1391]
end Moulin.Proof.Lines.Met
