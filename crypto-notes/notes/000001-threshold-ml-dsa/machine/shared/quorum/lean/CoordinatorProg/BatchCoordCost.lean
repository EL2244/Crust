import CoordinatorProg.BatchCoordCostA
import CoordinatorProg.BatchCoordEntry
/-! The costs of the coordinator of a batch. -/
namespace Threshold.BatchCoordProg
open Threshold.JCode
theorem batchCoord_cost : ∀ p ∈ [batchCoord.open, batchCoord.note, batchCoord.sheet, batchCoord.form, batchCoord.load, batchCoord.list, batchCoord.tell, batchCoord.step, batchCoord.same], ∃ n, n < 2 ^ 31 ∧ p.cost = some n := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨batchEntry_cost _, batchEntry_cost _, batchEntry_cost _, batchEntry_cost _, batchEntry_cost _, batchEntry_cost _, batchEntry_cost _, batchEntry_cost _, batchEntry_cost _⟩
end Threshold.BatchCoordProg
