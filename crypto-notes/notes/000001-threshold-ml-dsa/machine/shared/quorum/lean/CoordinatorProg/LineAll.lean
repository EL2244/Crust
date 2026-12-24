import CoordinatorProg.LineOpen
import CoordinatorProg.LineNote
import CoordinatorProg.LineSheet
import CoordinatorProg.LineForm
import CoordinatorProg.LineLoad
import CoordinatorProg.LineList
import CoordinatorProg.LineTell
import CoordinatorProg.LineStep
import CoordinatorProg.LineSame
import CoordinatorProg.BatchCoordCost
/-! The program of the coordinator of a batch follows its function. -/
namespace Threshold.JPf.Ln
open Threshold.Moulin.Out
theorem batchCoord_runs : L.BatchCoords JCode.batchCoord Rep Run :=
  ⟨line_open, line_note, line_sheet, line_form, line_load, line_list, line_tell, line_step, line_same, fun _ _ _ _ h =>
    ⟨by have := h.hd.2.2.2; rwa [Fm.length_bytesOf] at this, fun n k => by have := (h.ths n k).2; rwa [Fm.length_bytesOf] at this⟩, BatchCoordProg.batchCoord_cost⟩
end Threshold.JPf.Ln
