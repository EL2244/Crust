import CoordinatorProg.BatchEntry
import Coordinator.LedgerStmt
/-! The coordinator of a batch. -/
namespace Threshold.JCode
def batchCoord : Moulin.Out.BatchCoord := ⟨batchEntry .l_open, batchEntry .l_note, batchEntry .l_sheet, batchEntry .l_form, batchEntry .l_load, batchEntry .l_list, batchEntry .l_tell, batchEntry .l_step, batchEntry .l_same⟩
end Threshold.JCode
