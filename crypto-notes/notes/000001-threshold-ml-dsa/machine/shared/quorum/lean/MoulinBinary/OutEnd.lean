import MoulinBinary.End
import MoulinBinary.OutAll
import CoordinatorBinary.End
import Coordinator.YEnd
import Coordinator.CEnd
/-! The end theorem on the coordinator, on machine code. -/
namespace Threshold.Moulin.On
open Lang Processor Out JCode
theorem phaseEntry_tidy (e : PhaseEntry) : Tidy fun _ => phaseEntry e := by
  refine Tidy.of (fun _ => by cases e <;> decide +kernel) fun _ => ?_
  obtain ⟨x, hx, k⟩ := List.mem_map.1 (phaseEntry_mem e)
  rw [← k]
  exact ⟨(Small.PhaseCoordSrc.ok.entry x hx).2.1, (Small.PhaseCoordSrc.ok.entry x hx).2.2.1⟩
theorem phaseEntry_all : ∀ p ∈ [coordinator.open, coordinator.take, coordinator.next, coordinator.call, JCode.claims, disputeCoord.open, disputeCoord.take, disputeCoord.next, disputeCoord.call],
    ∃ e, phaseEntry e = p := by
  simp only [List.forall_mem_cons]
  exact ⟨⟨.r_open, rfl⟩, ⟨.r_take, rfl⟩, ⟨.r_next, rfl⟩, ⟨.r_call, rfl⟩, ⟨.r_claim, rfl⟩, ⟨.h_open, rfl⟩, ⟨.h_take, rfl⟩, ⟨.h_next, rfl⟩,
    ⟨.h_call, rfl⟩, nofun⟩
noncomputable def reductionF := reduceOn (shows JCode.entry) noDocket (reduceF (fun e => opened (JCode.entry e)) fits)
noncomputable def reductionD := reduceOn (shows JCode.entry) (noDocket, []) (F.reduceD (fun e => opened (JCode.entry e)) fits)
noncomputable def reductionJ := reduceOn (shows JCode.entry) ⟨0, 0, [], [], [], []⟩ (reduceT tailJ evJ (fun e => opened (JCode.entry e)) fits)
/-- **Phases finish, failures have findings, and no honest party is named, with parties and coordinator on machine code.** -/
theorem viaCoordinator : CoordinatorOn (moulin JCode.entry) JCode.entry (phaseCoord phaseEntry) phaseEntry coordinator JCode.claims disputeCoord reductionF reductionD reductionJ :=
  have r := refines_opened (room_eq ▸ JPf.refines)
  have l := laid_opened laid
  coordinator_on (fun i => (carried i).1) tidy (fun i => (coordinator_carried i).1) phaseEntry_tidy phaseEntry_all
    (finishes_of r l RPf.serves_keep holds holds2 signs) (F.finds_of r l RPf.serves_keep F.firsts F.found)
    (Y.copied_of r l RPf.serves_keep F.firsts holds holds2 signs F.found) (C.judges_of r JPf.sits)
end Threshold.Moulin.On
