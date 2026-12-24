import MoulinBinary.End
import MoulinBinary.OutAll
import MoulinBinary.BatchCoordAll
import CoordinatorBinary.BatchCoord.End
import Coordinator.LEnd
import Coordinator.TEnd
/-! The end theorem on tables and batches, on machine code. -/
namespace Threshold.Moulin.On
open Lang Processor Out JCode
theorem batchEntry_tidy (e : BatchEntry) : Tidy fun _ => batchEntry e := by
  refine Tidy.of (fun _ => by cases e <;> decide +kernel) fun _ => ?_
  obtain ⟨x, hx, k⟩ := List.mem_map.1 (batchEntry_mem e)
  rw [← k]
  exact ⟨(Small.BatchCoordSrc.ok.entry x hx).2.1, (Small.BatchCoordSrc.ok.entry x hx).2.2.1⟩
noncomputable def reductionT := reduceOn (shows JCode.entry) noCopies (reduceG C.tailT E2E.RO.finHeld (fun e => opened (JCode.entry e)) fits)
noncomputable def reductionB {α : Type} (a : α) := reduceOn (shows JCode.entry) a (L.reduceB α (fun e => opened (JCode.entry e)) fits)
/-- **Tables are true, and the tests in a batch name no honest party, with parties and coordinator on machine code.** -/
theorem viaBatchCoord : BatchCoordOn (moulin JCode.entry) JCode.entry (Processor.batchCoords batchEntry) batchEntry batchCoord reductionT (reductionB (noRaw, noDocket)) (reductionB [])
    (reductionB ⟨0, noRaw, []⟩) :=
  have r := refines_opened (room_eq ▸ JPf.refines)
  batchCoord_on (fun i => (carried i).1) tidy (fun i => (batchCoord_carried i).1) batchEntry_tidy (by
      simp only [List.forall_mem_cons]
      exact ⟨⟨.l_open, rfl⟩, ⟨.l_note, rfl⟩, ⟨.l_sheet, rfl⟩, ⟨.l_form, rfl⟩, ⟨.l_load, rfl⟩, ⟨.l_list, rfl⟩, ⟨.l_tell, rfl⟩, ⟨.l_step, rfl⟩,
        ⟨.l_same, rfl⟩, nofun⟩) _
    (C.tables_of r) (L.agrees_of r (laid_opened laid) L.laidB JPf.Ln.batchCoord_runs) (L.lines_of r L.ids (fun _ _ _ _ => id) JPf.Ln.batchCoord_runs)
    (L.lists_of r L.laidB JPf.Ln.batchCoord_runs)
end Threshold.Moulin.On
